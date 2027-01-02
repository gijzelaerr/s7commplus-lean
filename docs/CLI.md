# Command-line client

`s7commplus-lean-cli` is the command-line front end of the Lean client. Build it with
`lake build s7commplus-lean-cli`.

```console
lake exe s7commplus-lean-cli 127.0.0.1 PORT read 1 0 4
lake exe s7commplus-lean-cli 127.0.0.1 PORT read-multi 1:0:4 7:0:4 99:0:1
lake exe s7commplus-lean-cli --sessionkey HOST 102 read-lids 0x8A0E005A 11
lake exe s7commplus-lean-cli --sessionkey HOST 102 read-tag GT_Scratch_Opt.Counter
lake exe s7commplus-lean-cli --sessionkey HOST 102 read-tags GT_Scratch_Opt.Counter GT_Scratch_Opt.Total
lake exe s7commplus-lean-cli --sessionkey HOST 102 type-info
```

Connection options, before the host:

- `--sessionkey` opens a V1 SessionKey session (key families 00 and 01);
  `--password PW` legitimates it.
- `--test-key2 HEX` uses a given key2 instead of a random one; it exists for the
  emulator, which holds a configured session key.
- `--renew` renews the SessionKey before running the command.
- `--session-role N` asks for a ServerSession.Role at connect, as s7commplus's `session_role`; without it none is asked for.
- `--emulator` selects the emulator's reply IntegrityId layout instead of a controller's.

Commands:

| Command | What it does |
| --- | --- |
| `read DB START SIZE`, `write DB START HEX` | Absolute data-block access (standard-access blocks only) |
| `read-lids AREA LID...` | Read one variable by access area and LID path; a data block's area is `0x8A0E0000` plus its number. Reaches optimized blocks |
| `read-tag BLOCK.TAG` | Read by name, such as `Motor.Speeds[3]` or `Grid[1,0]`, resolved through the type information |
| `read-values NAME...` | Tags, structs and arrays by name, decoded: one line per name, a struct as `{.member=value;...}`, an array as `[value;...]`, as s7commplus `read_values()` puts them together |
| `copy-value SOURCE TARGET` | Read one value and write it to another tag, struct or array of the same shape |
| `properties DB\|FB\|FC\|OB\|SFB\|SFC BLOCK` | The properties of a block given by name or number, as s7commplus `block_properties()`; a system block is also found as FB or FC |
| `read-multi DB:START:SIZE...`, `write-multi DB:START:HEX...`, `read-lids-multi AREA:LID:LID...`, `write-lids-multi AREA:LID:LID=HEX...`, `read-tags BLOCK.TAG...` | Several items in as few requests as the limits allow, one line per item: the value, `ok` or `error 0xCODE`. `--max-items N` and `--max-request-bytes N` change the limits (0 turns one off) |
| `browse` | The data blocks, by number and name |
| `program-objects` | Every object of the program, children before their parent: `RID CLASS NUMBER LANGUAGE KNOWHOW UNLINKED NAME` (`-` for an absent number or language), as s7commplus `program_objects()` lists them |
| `explore-xml RID ZLIB_DICTS_DIR` | The first zlib document (block interface, IdentES and so on) in the object's EXPLORE reply, as s7commplus `explore_xml()` finds it, or `none` |
| `symbols` | Every tag of every data block, then of the process areas (IArea, QArea, MArea, S7Timers, S7Counters), with its access sequence and datatype, as s7commplus's browse() prints it: only tags of the types browse() lists (`typeinfo.SUPPORTED_SOFTDATATYPES`) |
| `symbols BLOCK...` | The tags of the data blocks with these names or numbers only, from one EXPLORE per type instead of the whole type information, as s7commplus's browse(datablocks=...) |
| `type-info`, `type-of AREA` | The type-information objects, and the type-info id of an access area |
| `cpu-state`, `station-name`, `network-parameters`, `block-properties RID [ZLIB_DICTS_DIR]`, `identify`, `clock` | The CPU's operating state, the station name, the interface X1's IP settings and device name, a block's properties (with the preset dictionaries also its IdentES author, family, user-defined ID, version and data block kind), the I&M records and module name, the PLC clock |
| `comments ZLIB_DICTS_DIR` | The comments typed in TIA Portal on every data block member and process-area tag, one `NAME<TAB>LANGUAGE<TAB>TEXT` line each (tabs, line ends and backslashes escaped), as s7commplus `get_comments()` resolves them. The preset dictionaries are LGPL-3.0 and not shipped: pass the zlib_dicts directory of the s7commplus package |
| `tag-details [BLOCK...]` | The tags `symbols` lists, one line each with what TIA Portal's block editor shows: retain, accessible and writable from HMI, visible in HMI (`yes` or `no`) |
| `languages` | The LCIDs of the project languages |
| `text-lists [LCID...]` | The text lists of the program and of the system diagnostics: `name NAME NUMBER`, then `NUMBER LCID VALUE TEXT` (0 for texts of no language) |
| `alarm-texts [LCID...]` | The texts of every alarm the PLC can raise: `ID LCID KIND TEXT`, KIND `info`, `alarm` or `additional1` to `additional9` |
| `alarm-classes` | The alarm classes: `class ID NAME PRIORITY ACKNOWLEDGE`, then `display-name` and `short-name` lines with `ID LCID TEXT` |
| `alarm-messages` | The active alarms with their values and text lists filled in: `alarm ID STATE CLASS PRODUCER PRIORITY`, then `info` and `alarm` lines with `ID LCID TEXT` |
| `program-structure` | The blocks and tag tables with their folders: `block RID TYPE NUMBER NAME SUBTYPE LANGUAGE MODIFIED FOLDER`, `tag-table NAME MODIFIED FOLDER`, folders joined by `/` |
| `cycle-time`, `memory-usage`, `limits` | The cycle times in nanoseconds, the size and use of each memory in bytes, and how many tags and subscriptions the CPU allows its clients |
| `snapshot DB` | Every value of a data block at once: its type info, its layout stamp and the bytes of its three parts |
| `load-snapshot DB TYPE_INFO LAYOUT_STAMP CLASSIC RETAIN VOLATILE --allow-control`, `reset-to-start-values DB --allow-control` | Write a snapshot, as `snapshot` prints it, or the start values back to a data block. It overwrites every value of the block and needs `--session-role 1`. Nothing is written when the block has another layout |
| `traces`, `stored-traces` | The trace jobs, and the measurements saved on the memory card, with their recordings in hex |
| `create-trace NAME REQUEST TRIGGER INTERPRETATION SIZE --allow-control`, `enable-trace ID on\|off --allow-control`, `delete-trace ID --allow-control`, `delete-stored-trace ID --allow-control` | Install, start, stop or delete a trace job. The byte strings, in hex, are those of a trace that TIA Portal made. Never run on a controller |
| `watch-block COUNT NAME REQUEST TRIGGER --allow-control` | Install a block watch, as TIA Portal's online view of a block does, print COUNT reports (`SEQUENCE ENABLED BYTES`) and remove it. Never run on a controller |
| `subscribe COUNT AREA:LID:LID...` | Subscribe to the variables, print COUNT notifications (`REF=HEX` or `REF=error STATUS` per item) and unsubscribe |
| `reconnect` | Close the session and open another with the same parameters, as s7commplus `reconnect()` |
| `subscribe-reconnect COUNT AREA:LID:LID...` | Subscribe, print COUNT notifications, reconnect, recreate the subscription as s7commplus `resubscribe()` does (`restored OLD NEW`), print COUNT more and unsubscribe |
| `alarms`, `subscribe-alarms COUNT` | The active alarms, one line per alarm after a count, or subscribe to alarms, print COUNT alarm notifications and unsubscribe |
| `set-clock NS --allow-control`, `set-operating-state STOP\|RUN --allow-control` | Set the PLC clock (nanoseconds since 1970, UTC) or switch the CPU to STOP or RUN and wait until it gets there. Refused without `--allow-control` |

The fields of a line are separated by tabs; tabs, line ends and backslashes in a text are escaped, and `-` stands for an
absent value or no bytes.

`s7commplus-lean-tls-cli` in [`tls/`](tls/README.md) runs the same commands over TLS 1.3,
using [tls13-lean](https://github.com/pb64-lean/tls13-lean) (pure Lean over HACL*; needs
a C compiler, Linux). Most current S7-1500s and S7-1200s from FW V4.3 accept only TLS
sessions; the plain CLI reports their SERVICE_TLS_ONLY refusal.
