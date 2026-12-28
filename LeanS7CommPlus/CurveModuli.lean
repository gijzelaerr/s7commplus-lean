import LeanS7CommPlus.PrimeField

/-!
# The two curve moduli are prime

2¹⁶⁰ − 47 (the SessionKey blob's curve) and P-256's modulus, by primitive roots
(`PrimeField.Certificate`).
-/
namespace LeanS7CommPlus.PrimeField

/-- 2¹⁶⁰ − 47. -/
def blobModulus : Nat := 2 ^ 160 - 47

/-- P-256's 2²⁵⁶ − 2²²⁴ + 2¹⁹² + 2⁹⁶ − 1 (FIPS 186-4, D.1.2.3). -/
def p256Modulus : Nat := 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1

private def smallPrimes : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 31, 41, 53, 71, 107, 109, 157, 173, 179, 181, 197, 229, 241, 257, 313, 641, 661, 727,
  757, 881, 919, 941]

private def chain : List Certificate := [
  ⟨1087, 3, [2, 3, 181]⟩,
  ⟨1531, 2, [2, 3, 3, 5, 17]⟩,
  ⟨2411, 6, [2, 5, 241]⟩,
  ⟨2801, 3, [2, 2, 2, 2, 5, 5, 7]⟩,
  ⟨3677, 2, [2, 2, 919]⟩,
  ⟨3769, 7, [2, 2, 2, 3, 157]⟩,
  ⟨4349, 2, [2, 2, 1087]⟩,
  ⟨8693, 2, [2, 2, 41, 53]⟩,
  ⟨17387, 2, [2, 8693]⟩,
  ⟨17449, 14, [2, 2, 2, 3, 727]⟩,
  ⟨18169, 11, [2, 2, 2, 3, 757]⟩,
  ⟨40813, 2, [2, 2, 3, 19, 179]⟩,
  ⟨65537, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨78283, 3, [2, 3, 3, 4349]⟩,
  ⟨155653, 2, [2, 2, 3, 7, 17, 109]⟩,
  ⟨490463, 14, [2, 7, 53, 661]⟩,
  ⟨622613, 2, [2, 2, 155653]⟩,
  ⟨704251, 2, [2, 3, 3, 5, 5, 5, 313]⟩,
  ⟨6700417, 5, [2, 2, 2, 2, 2, 2, 2, 3, 17449]⟩,
  ⟨204061199, 11, [2, 11, 23, 107, 3769]⟩,
  ⟨269400181, 6, [2, 2, 3, 5, 7, 229, 2801]⟩,
  ⟨5926803983, 5, [2, 11, 269400181]⟩,
  ⟨34282281433, 17, [2, 2, 2, 3, 7, 204061199]⟩,
  ⟨66417393611, 6, [2, 5, 53, 173, 197, 3677]⟩,
  ⟨82963182251, 2, [2, 5, 5, 5, 13, 41, 622613]⟩,
  ⟨198591845047, 3, [2, 3, 7, 17, 17, 941, 17387]⟩,
  ⟨11290956913871, 13, [2, 5, 17, 66417393611]⟩,
  ⟨46076956964474543, 5, [2, 23, 18169, 78283, 704251]⟩,
  ⟨379959277835395773058806460021, 2, [2, 2, 3, 5, 31, 197, 881, 5926803983, 198591845047]⟩,
  ⟨774023187263532362759620327192479577272145303, 3, [2, 3, 3, 2411, 34282281433, 11290956913871,
    46076956964474543]⟩,
  ⟨835945042244614951780389953367877943453916927241, 11, [2, 2, 2, 3, 3, 3, 5,
    774023187263532362759620327192479577272145303]⟩,
  ⟨1461501637330902918203684832716283019655932542929, 3, [2, 2, 2, 2, 71, 40813, 82963182251,
    379959277835395773058806460021]⟩,
  ⟨115792089210356248762697446949407573530086143415290314195533631308867097853951, 6, [2, 3, 5, 5, 17, 257, 641,
    1531, 65537, 490463, 6700417, 835945042244614951780389953367877943453916927241]⟩]

private theorem chain_valid : chainValid chain smallPrimes = true := by decide +kernel

private theorem small_primes : ∀ q ∈ smallPrimes, IsPrime q := by
  have trial : smallPrimes.all (fun p => decide (2 ≤ p) && (List.range p).all fun d => d < 2 || p % d != 0) = true := by
    decide +kernel
  exact fun q hq => isPrime_of_trial (List.all_eq_true.mp trial q hq)

private theorem modulus_of_chain {p : Nat} (large : 3 ≤ p) (c : Certificate) (member : c ∈ chain) (same : c.modulus = p) :
    PrimeModulus p := by
  obtain ⟨valid, factors⟩ := chain_prime chain smallPrimes small_primes chain_valid c member
  subst same
  exact ⟨Certificate.prime valid factors, large, fun _ => Certificate.fermat valid factors⟩

private theorem in_chain (p : Nat) (h : (chain.any fun c => c.modulus == p) = true) : ∃ c ∈ chain, c.modulus = p := by
  obtain ⟨c, member, same⟩ := List.any_eq_true.mp h
  exact ⟨c, member, by simpa using same⟩

instance blobModulus_prime : PrimeModulus blobModulus :=
  let ⟨c, member, same⟩ := in_chain blobModulus (by decide +kernel)
  modulus_of_chain (by decide +kernel) c member same

instance p256Modulus_prime : PrimeModulus p256Modulus :=
  let ⟨c, member, same⟩ := in_chain p256Modulus (by decide +kernel)
  modulus_of_chain (by decide +kernel) c member same

end LeanS7CommPlus.PrimeField
