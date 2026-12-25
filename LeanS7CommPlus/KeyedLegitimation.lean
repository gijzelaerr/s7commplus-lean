import LeanS7CommPlus.TlsLegitimation

/-!
# Confirming a SessionKey legitimation

A password legitimation in a V1 SessionKey session (`LeanS7CommPlus.Legitimation`) is
checked the way the TLS exchange is (`LeanS7CommPlus.TlsLegitimation`): the client reads
the effective protection level (address 1842) before it, legitimates only when the level is
above full access (1), and reads the level again afterwards. It succeeded only if the PLC
accepted the answer and the level dropped (`Client.finishSessionKeyW`).

s7commplus legitimates a SessionKey session without reading the level first
(`connection.py`: activation, `_post_auth_legitimation`, the IntegrityId skip, then one
level read). The read before is the one TIA Portal sends: going online with a CPU 1211C FW
V4.5.2 configured as V4.2 (key family 01, access-level password; capture of 2026-12-01), it
reads address 1842 with the generic GetVarSubstreamed layout before the challenge, and the
CPU answers UDInt 3.
-/

namespace LeanS7CommPlus

/-- What a keyed legitimation did. Each constructor carries the fact that justifies it. -/
inductive KeyedLegitimation where
  /-- The PLC already grants full access: nothing was sent. -/
  | notNeeded (level : UInt32) (full : level ≤ 1)
  /-- The PLC accepted the answer and the protection level dropped. -/
  | legitimated (before after : UInt32) (dropped : after < before)

/-- The read of the effective protection level, before and after a keyed legitimation. -/
def protectionLevelRead : Request := .getVarSubstreamed AttributeId.effectiveProtectionLevel

end LeanS7CommPlus
