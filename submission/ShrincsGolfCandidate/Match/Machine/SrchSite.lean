import ShrincsGolfCandidate.Match.Machine.SgSearchFrame
import ShrincsGolfCandidate.Match.Machine.SgSite

/-!
# Native sign search sites (SRCH unit, PR 898 port): what unit D proves

The SRCH files take the native layout only through these facts. They are proved from unit D's `CodeAt` lemmas
(`SgVmSpec`, `SgSite`) for unit A's layout.
-/

set_option maxRecDepth 8000

namespace ShrincsGolfCandidate.S2769.Machine.SgNat

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.Sr

/-- Word 1 of `ms_far` in the native image: `jal x0, u_fail` (898's `ms_far[1]`, re-aimed at our `u_fail`). -/
def natFar1 : BitVec 32 := 0x0140106f#32

/-- The native search carries 898's sign search (SR's sign site). -/
private theorem mv {p q : Word} {code : List (BitVec 32)} (h : p = q) (c : CodeAt emuSignImage q code) :
    CodeAt emuSignImage p code := h ▸ c

theorem srAt_nat : SrAtSign emuSignImage sgB where
  go := mv (by decide) codeAt_NAT_ms_go
  base := mv (by decide) codeAt_NAT_ms_base
  kids := mv (by decide) codeAt_NAT_ms_kids
  htip := by rw [if_pos rfl]; exact codeAt_sgHtip
  site := Or.inl rfl
  fix := by rw [if_pos rfl]; exact codeAt_sgFix
  pad := by rw [if_pos rfl, if_pos rfl]; exact codeAt_sgPad
  few := by rw [if_pos rfl, if_pos rfl]; exact codeAt_sgFew
  append := mv (by decide) codeAt_NAT_ms_append
  link := mv (by decide) codeAt_NAT_ms_link
  mark := mv (by decide) codeAt_NAT_ms_mark
  sort := .inr (by
    have c := CodeAt.sub codeAt_NAT_ms_twins 6 Compact.CODE_sort.length (by decide)
    rw [show (NAT_CODE_shortTwins.drop 6).take Compact.CODE_sort.length = Compact.CODE_sort by decide +kernel] at c
    exact mv (by decide) c)
  pair := mv (by decide) codeAt_NAT_ms_pair
  next := mv (by decide) codeAt_NAT_ms_next_pair
  read := mv (by decide) codeAt_NAT_ms_read
  hout := .inr (mv (by decide) codeAt_NAT_hout_nodem)
  merge := mv (by decide) codeAt_NAT_hash_merge_m
  search := SearchAt.of_body codeAt_sgSearch_body
  hjoin := codeAt_sgHjoin
  twins := codeAt_sgTwins6

/-- Our native frame around it, with 898's word 28. -/
theorem natSite : Top.SavedEntry.NatSite emuSignImage where
  pro := by
    have c := CodeAt.sub codeAt_NAT_ms_search 0 39 (by decide)
    rw [show (NAT_CODE_ms_search.drop 0).take 39 = Top.SavedEntry.natPro by decide +kernel] at c
    exact mv (by decide) c
  exit := CodeAt.sub codeAt_NAT_ms_search 346 7 (by decide)
  top := by
    have c := CodeAt.sub codeAt_NAT_ms_search 0 101 (by decide)
    rw [show (NAT_CODE_ms_search.drop 0).take 101 = Top.SavedEntry.natTop by decide +kernel] at c
    exact mv (by decide) c

/-- `ms_far[1]` jumps to `u_fail` (898: the flagged stop fails at once). -/
theorem codeAt_natFar1 : CodeAt emuSignImage (NAT_PC_ms_far + 4#64) [natFar1] := by
  have c := CodeAt.sub codeAt_NAT_ms_far 1 1 (by decide)
  rw [show (NAT_CODE_ms_far.drop 1).take 1 = [natFar1] by decide] at c
  exact mv (by decide) c

/-- Unit A's stub `C1` (0x2518): `addi x7,x0,7; j hout_node_c1` (our `SignOut.reduceCode` node path). `ms_f` word 74 calls it. -/
abbrev sgC1 : Word := 0x2518#64
def c1Code : List (BitVec 32) := [0x00700393#32, 0x86dff06f#32]

/-- The stub `C1`. -/
theorem codeAt_c1 : CodeAt emuSignImage sgC1 c1Code := by
  rw [show c1Code = NAT_CODE_stubC1 by decide]; exact codeAt_NAT_stubC1

/-! ### Derived (not provisional) -/

theorem codeAt_few : CodeAt emuSignImage sgFew sgFewCode := by simpa using srAt_nat.few
theorem codeAt_fix : CodeAt emuSignImage sgFix CODE_ms_fix := by simpa using srAt_nat.fix
theorem codeAt_htip : CodeAt emuSignImage (ad sgB 396) sgHtip := by simpa using srAt_nat.htip
theorem codeAt_hjoin : CodeAt emuSignImage (ad sgB 381) sgHjoin := srAt_nat.hjoin

end ShrincsGolfCandidate.S2769.Machine.SgNat
