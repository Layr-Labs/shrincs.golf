import ShrincsGolfCandidate.Match.Machine.ImgKeygen

/-!
# Search sites: where `ms_search` finds the routines it reaches only by jumps (SR unit, PR 898 port)

The words of `ms_search` itself are position independent. Three routines are reached through jump words whose
offsets depend on the layout of the image: `ms_fix` (through the jump table at `ms_htip` words 12..23), the tip pad
and `ms_f` (the sign-only paths). A site is given by the base `b` of `ms_search`.

* `sg*`: the sign site (native search of `emuSignImage`, `b = NAT_PC_ms_search = 0x1378`).
* `kg*`: the keygen site (`b = KG_B_ms_search`, the virtual base of the short keygen frame).

**Sign values: unit D (2026-12-14), from unit A's native layout** (natSgCode = 0x1328 + 4 i): `SG_tip_pad` at 0x2c88,
`ms_fix` at 0x2d18, `SG_ms_f` at 0x2f18; the words are natSgCode's (`SgSite.lean` proves them equal to the
`SgVm.NAT_CODE_*` lists and gives the `CodeAt emuSignImage` facts). The keygen site is the keygen port's ImgKeygen
(port898k, 09:10). The proofs compute every jump target from these words by `decide`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

/-! ### Sign site -/

abbrev sgB : BitVec 64 := 0x1378#64
abbrev sgFix : BitVec 64 := 0x2d18#64
abbrev sgPad : BitVec 64 := 0x2c88#64
abbrev sgFew : BitVec 64 := 0x2f18#64
/-- Word 101 of the sign search: a jump into `ms_f` (`ms_f` word 108). -/
abbrev sgPatch : BitVec 32 := 0x3bd0106f#32
def sgSearch : List (BitVec 32) := CODE_ms_search.set 101 sgPatch
def sgHjoin : List (BitVec 32) := CODE_ms_hjoin.set 1 0x61c0106f#32
def sgTwins : List (BitVec 32) := CODE_ms_twins.set 3 0x5e00106f#32
def sgPadCode : List (BitVec 32) := [
  0x00139593#32, 0x00b383b3#32, 0x00539393#32, 0x000705b7#32, 0x00b383b3#32, 0x00001537#32, 0x01253423#32, 0x0003b583#32, 0x0083b603#32, 0x0103b683#32,
  0x00b53823#32, 0x00c53c23#32, 0x0203b583#32, 0x0283b603#32, 0x0303b703#32, 0x02b53023#32, 0x02c53423#32, 0x0403b583#32, 0x0483b603#32, 0x0503b783#32,
  0x02b53823#32, 0x02c53c23#32, 0x00171713#32, 0x00279793#32, 0x00e6e6b3#32, 0x00f6e6b3#32, 0x02869693#32, 0x00d36333#32, 0x021c9593#32, 0x00b36333#32,
  0x00653023#32, 0x00000293#32, 0x04000593#32, 0x04050613#32, 0x00000073#32, 0x870ff06f#32]
def sgHtip : List (BitVec 32) := [
  0x020b9a63#32, 0x0304b303#32, 0x01041393#32, 0x00730333#32, 0xf0030313#32, 0x01035393#32, 0x414405b3#32, 0x0075fa63#32, 0x40b385b3#32, 0x00b383b3#32,
  0x01059593#32, 0x00b30333#32, 0x2b00106f#32, 0x53c0106f#32, 0x3380106f#32, 0x34c0106f#32, 0x3880106f#32, 0x3c40106f#32, 0x4000106f#32, 0x43c0106f#32,
  0x45c0106f#32, 0x4880106f#32, 0x4b40106f#32, 0x4e00106f#32]
def sgFewCode : List (BitVec 32) := [
  0x06113c23#32, 0x414403b3#32, 0x00639313#32, 0x000c02b7#32, 0x00530333#32, 0x00033603#32, 0x00833683#32, 0x01033703#32, 0x02033783#32, 0x02833803#32,
  0x03033883#32, 0x0023d593#32, 0x03059593#32, 0x0125e5b3#32, 0x0033f393#32, 0x01039393#32, 0x0304b503#32, 0x00750533#32, 0x021c9313#32, 0x00656533#32,
  0xe51fe0ef#32, 0x00347713#32, 0x01071713#32, 0x10000337#32, 0x00676733#32, 0x000058b7#32, 0x9a08b883#32, 0x00600813#32, 0x0900006f#32, 0x00053603#32,
  0x120b8a63#32, 0x002a5293#32, 0x12546663#32, 0x00853683#32, 0x0005b783#32, 0x0085b803#32, 0x006402b7#32, 0x00b41313#32, 0x006282b3#32, 0x08013383#32,
  0x03039313#32, 0x02b35313#32, 0x00530333#32, 0x01833703#32, 0x0103d393#32, 0x00539393#32, 0x005383b3#32, 0x4183b883#32, 0x0304b503#32, 0x001a5293#32,
  0x0c546463#32, 0x40540333#32, 0x00135593#32, 0x03059593#32, 0x0125e5b3#32, 0x00137313#32, 0x01031313#32, 0x00650533#32, 0xdb9fe0ef#32, 0x00147713#32,
  0x01071713#32, 0x000058b7#32, 0x9988b883#32, 0x00500813#32, 0x30070713#32, 0x006407b7#32, 0x00a41293#32, 0x005787b3#32, 0x005c9293#32, 0x005787b3#32,
  0x00001337#32, 0x02033023#32, 0x02033423#32, 0x08700693#32, 0xcd8ff0ef#32, 0x01181863#32, 0x00a7b023#32, 0x00b7b423#32, 0x00c7b823#32, 0x04080263#32,
  0x00001337#32, 0x02861393#32, 0x00e3e3b3#32, 0x00733023#32, 0x00a33823#32, 0x00b33c23#32, 0x00000293#32, 0x00030513#32, 0x04000593#32, 0x04030613#32,
  0x00000073#32, 0x00100393#32, 0x02139393#32, 0x00770733#32, 0xfff80813#32, 0xfa9ff06f#32, 0x00c7bc23#32, 0x00000613#32, 0x07813083#32, 0x00008067#32,
  0x002a5293#32, 0x405405b3#32, 0x03059593#32, 0x0125e5b3#32, 0xd01fe0ef#32, 0x07813083#32, 0xcc5fe06f#32, 0x8b1fe06f#32, 0x040b8863#32, 0x001a5293#32,
  0x04546463#32, 0x006402b7#32, 0x00a41313#32, 0x006282b3#32, 0x00539313#32, 0x006282b3#32, 0x0182b303#32, 0x006fb823#32, 0x00730337#32, 0x00541393#32,
  0x00730333#32, 0x0002b383#32, 0x00733023#32, 0x0082b383#32, 0x00733423#32, 0x0102b383#32, 0x00733823#32, 0xbfcfe06f#32, 0x000fb823#32, 0xbf4fe06f#32,
  0x00000893#32, 0x080b8863#32, 0x001a5293#32, 0x08546463#32, 0x00640537#32, 0x00a41313#32, 0x00650533#32, 0x005c9613#32, 0x00c50633#32, 0x00100f93#32,
  0x030f9f93#32, 0x02050593#32, 0x06c5f063#32, 0x01868713#32, 0x0006be03#32, 0x0086be83#32, 0x01853f03#32, 0x00073283#32, 0x03c29863#32, 0x00873283#32,
  0x03d29463#32, 0x0185b283#32, 0x03e29063#32, 0x00100893#32, 0x0106b283#32, 0x01f2e2b3#32, 0x0056b823#32, 0x01073283#32, 0x01f2e2b3#32, 0x00573823#32,
  0x01870713#32, 0x02058593#32, 0xfcc5e2e3#32, 0x01868693#32, 0x02050513#32, 0xfa1ff06f#32, 0x00008067#32, 0x991fe06f#32]

/-! ### Keygen site -/

abbrev kgB : BitVec 64 := KG_B_ms_search
abbrev kgFix : BitVec 64 := KG_PC_ms_fix
abbrev kgPad : BitVec 64 := KG_PC_tip_pad
abbrev kgFew : BitVec 64 := KG_PC_ms_f
abbrev kgHtip : List (BitVec 32) := CODE_KG_ms_htip
abbrev kgPadCode : List (BitVec 32) := CODE_KG_tip_pad
abbrev kgFewCode : List (BitVec 32) := CODE_KG_ms_f

theorem sg_ne_kg : sgB ≠ kgB := by decide
/-- The tip pad differs only in its last word (the jump back). -/
theorem pad_take : sgPadCode.take 35 = kgPadCode.take 35 := by decide

end ShrincsGolfCandidate.S2769.Machine.Sr
