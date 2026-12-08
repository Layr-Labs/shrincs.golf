import ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
import ShrincsGolfCandidate.M167_2832.Machine.SgMilli

/-!
# `M167_2832` Compact `ht_sign`: Code and Copy Helpers (`SgHs2Code.lean`)

`CODE_ht_sign2` is the compact `ht_sign` (193 insns at `SG_PC_ht_sign`). Its last 18 insns
(`HS2_HELPER`, idx `175..192`) are three internal helpers:
- `csk` (idx `175`, link `t5`): copies `a4` nodes from `t1` (stride 32) to `NARR[t0 ..]`, skipping
  source index `a3`; the result is `splitPrefix nodes a3 a4`.
- `cp3` (idx `186`, link `t6`): loads the node at `[t1]` into `a0..a2`, then falls into `st3`.
- `st3` (idx `189`, link `t6`): stores `a0..a2` to `[t0]`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgHs2Code

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgMilli

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

def CODE_ht_sign2 : List (BitVec 32) := [
  0xf4010113#32, 0x5fc002ef#32, 0x06a13423#32, 0x06b13823#32, 0x06c13c23#32, 0x08d13023#32, 0x08e13423#32, 0x08f13823#32,
  0x00000a13#32, 0x00fffdb7#32, 0x680d8d93#32, 0x080d8d93#32, 0x000012b7#32, 0x0e02b303#32, 0x000db383#32, 0x010dbe03#32,
  0x01c383b3#32, 0x00735ab3#32, 0x003a1393#32, 0x007282b3#32, 0x0e82bb03#32, 0x001b4b93#32, 0x008dbc03#32, 0x018dbc83#32,
  0x020dbd03#32, 0xfffd0d13#32, 0x00300293#32, 0x025a1263#32, 0x200b8293#32, 0x00529293#32, 0x00050337#32, 0x005302b3#32,
  0x0002b503#32, 0x0082b583#32, 0x0102b603#32, 0x0200006f#32, 0x000a0513#32, 0x000a8593#32, 0x000b8613#32, 0x00000693#32,
  0x000c8713#32, 0x000d0793#32, 0x9d9fe0ef#32, 0x000012b7#32, 0x36028293#32, 0x24000fef#32, 0x030db603#32, 0xe45fe0ef#32,
  0x000012b7#32, 0x004a1313#32, 0x006282b3#32, 0x0aa2b023#32, 0x0ab2b423#32, 0x00060413#32, 0x000012b7#32, 0x0152b423#32,
  0x01028293#32, 0x06810313#32, 0x20000fef#32, 0x03061e13#32, 0x01028293#32, 0x08010313#32, 0x1f000fef#32, 0x03161e93#32,
  0x0002b823#32, 0x0002bc23#32, 0x004b1293#32, 0x014282b3#32, 0x00829293#32, 0x0042e493#32, 0x01c4e4b3#32, 0x01d4e4b3#32,
  0x00000913#32, 0x038db983#32, 0x00d00293#32, 0x0a513423#32, 0x01891313#32, 0x0064e333#32, 0x00001537#32, 0x00653023#32,
  0x00000293#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32, 0x00063503#32, 0x00863583#32, 0x01063603#32,
  0x048db683#32, 0x050db703#32, 0x058db783#32, 0xd31fe0ef#32, 0x040db283#32, 0x00557863#32, 0x030db303#32, 0x026573b3#32,
  0x00838a63#32, 0x00190913#32, 0xfb3964e3#32, 0x000a0513#32, 0x0e00006f#32, 0x000012b7#32, 0x07028293#32, 0x003a1313#32,
  0x006282b3#32, 0x0122b023#32, 0x000a0513#32, 0xdf5ff0ef#32, 0x00300293#32, 0x0c5a0263#32, 0x000db403#32, 0xfff40493#32,
  0x00100293#32, 0x00929933#32, 0x00048513#32, 0x00000593#32, 0xbedff0ef#32, 0x06810293#32, 0x11c00fef#32, 0x00048513#32,
  0x00090593#32, 0xbd9ff0ef#32, 0x08010293#32, 0x10800fef#32, 0x0005c9b7#32, 0x60098993#32, 0x00549293#32, 0x013282b3#32,
  0x08010313#32, 0x012b6463#32, 0x06810313#32, 0x0dc00fef#32, 0x078db283#32, 0x00098313#32, 0x00000693#32, 0x00040713#32,
  0x09c00f6f#32, 0x00001337#32, 0x31033483#32, 0x0005d437#32, 0x80040413#32, 0x00549313#32, 0x00830333#32, 0x001a0293#32,
  0x00100713#32, 0x00070693#32, 0x07400f6f#32, 0x070db283#32, 0x00040313#32, 0x00048693#32, 0x000c8713#32, 0x06000f6f#32,
  0x001a0a13#32, 0x00400293#32, 0xdc5a62e3#32, 0xfff00513#32, 0x0c000293#32, 0x3c40006f#32, 0x000b0513#32, 0xc81ff0ef#32,
  0x200b0413#32, 0x00145413#32, 0x000032b7#32, 0x46028293#32, 0x000504b7#32, 0x00700913#32, 0x00144313#32, 0x00531313#32,
  0x00930333#32, 0x04400fef#32, 0x00145413#32, 0x02028293#32, 0xfff90913#32, 0xfe0912e3#32, 0xf6dff06f#32, 0x00529293#32,
  0x000023b7#32, 0x007282b3#32, 0x00000793#32, 0x00d78663#32, 0x01800fef#32, 0x02028293#32, 0x02030313#32, 0x00178793#32,
  0xfee7e6e3#32, 0x000f0067#32, 0x00033503#32, 0x00833583#32, 0x01033603#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32,
  0x000f8067#32
]

theorem CODE_ht_sign2_length : CODE_ht_sign2.length = 193 := rfl

/-- The three copy helpers (idx `175..192` of `CODE_ht_sign2`). -/
def HS2_HELPER : List (BitVec 32) := (CODE_ht_sign2.drop 175).take 18

/-! ### `splitPrefix` -/

/-- The first `c` nodes of `chs` without the one at index `s1i`. -/
def splitPrefix (chs : List Node) (s1i c : Nat) : List Node :=
  ((chs.take c).zipIdx).filterMap (fun (nd, i) => if i = s1i then none else some nd)

theorem splitPrefix_zero (chs : List Node) (s1i : Nat) : splitPrefix chs s1i 0 = [] := rfl

theorem splitPrefix_full (ly : Nat) (wdigs : WotsDigits) (chs : List Node) (hlen : chs.length = htL ly) :
    splitPrefix chs (step1Idx ly wdigs) (htL ly) = (splitStep1Chain ly wdigs chs).2 := by
  unfold splitPrefix splitStep1Chain; rw [← hlen, List.take_length]

theorem splitPrefix_succ {chs : List Node} {s1i c : Nat} (hc : c < chs.length) :
    splitPrefix chs s1i (c + 1) =
      if c = s1i then splitPrefix chs s1i c else splitPrefix chs s1i c ++ [chs.getD c 0] := by
  unfold splitPrefix
  rw [List.take_succ_eq_append_getElem hc, List.zipIdx_append, List.filterMap_append,
    List.length_take_of_le (Nat.le_of_lt hc)]
  simp only [Nat.zero_add, List.zipIdx_cons, List.zipIdx_nil, List.filterMap_cons, List.filterMap_nil]
  by_cases hEq : c = s1i
  · simp [hEq]
  · simp [hEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]

theorem splitPrefix_length {chs : List Node} {s1i c : Nat} (hc : c ≤ chs.length) :
    (splitPrefix chs s1i c).length = if c ≤ s1i then c else c - 1 := by
  induction c with
  | zero => simp [splitPrefix_zero]
  | succ c' ih =>
    rw [splitPrefix_succ (by omega)]
    by_cases hEq : c' = s1i
    · rw [if_pos hEq, ih (by omega), if_pos (by omega), if_neg (by omega)]; omega
    · rw [if_neg hEq, List.length_append, List.length_singleton, ih (by omega)]
      by_cases hlt : c' < s1i
      · rw [if_pos (by omega), if_pos (by omega)]
      · rw [if_neg (by omega), if_neg (by omega)]; omega

/-- Skipping index `0` of the whole list drops its head. -/
theorem splitPrefix_skip0 (l : List Node) : ∀ n, l.length = n → splitPrefix l 0 n = l.drop 1 := by
  have key : ∀ c, c ≤ l.length → splitPrefix l 0 c = (l.take c).drop 1 := by
    intro c
    induction c with
    | zero => intro _; rfl
    | succ c' ih =>
      intro hc
      rw [splitPrefix_succ (by omega), ih (by omega)]
      by_cases h0 : c' = 0
      · subst h0; rw [if_pos rfl]
        cases l with
        | nil => rfl
        | cons a t => rfl
      · rw [if_neg h0, List.take_succ_eq_append_getElem (by omega),
          List.drop_append_of_le_length (by rw [List.length_take]; omega)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show c' < l.length by omega)]
  intro n hn; subst hn; rw [key _ le_rfl, List.take_length]

theorem splitPrefix_single (nd : Node) : splitPrefix [nd] 1 1 = [nd] := rfl

theorem splitPrefix_length_mono {chs : List Node} {s1i c d : Nat} (hcd : c ≤ d) (hd : d ≤ chs.length) :
    (splitPrefix chs s1i c).length ≤ (splitPrefix chs s1i d).length := by
  rw [splitPrefix_length (by omega), splitPrefix_length hd]; split_ifs <;> omega

theorem splitPrefix_length_le {chs : List Node} {s1i c : Nat} (hc : c ≤ chs.length) :
    (splitPrefix chs s1i c).length ≤ c := by
  rw [splitPrefix_length hc]; split_ifs <;> omega

/-! ### Symbolic Blocks -/

private def hsSt3      : List (BitVec 32) := (HS2_HELPER.drop 14).take 3
private def hsLd3      : List (BitVec 32) := (HS2_HELPER.drop 11).take 3
private def hsCskInit  : List (BitVec 32) := (HS2_HELPER.drop 0).take 4
private def hsCskChk   : List (BitVec 32) := (HS2_HELPER.drop 4).take 1
private def hsCskNextA : List (BitVec 32) := (HS2_HELPER.drop 6).take 4
private def hsCskNextB : List (BitVec 32) := (HS2_HELPER.drop 7).take 3

shrincs_block hsSt3Sym      := symRun {} hsSt3      0x1000#64 6
shrincs_block hsLd3Sym      := symRun {} hsLd3      0x1000#64 6
shrincs_block hsCskInitSym  := symRun {} hsCskInit  0x1000#64 7
shrincs_block hsCskChkSym   := symRun {} hsCskChk   0x1000#64 4
shrincs_block hsCskNextASym := symRun {} hsCskNextA 0x1000#64 7
shrincs_block hsCskNextBSym := symRun {} hsCskNextB 0x1000#64 6

private theorem hsIndepSt3      : allPcIndep hsSt3      = true := rfl
private theorem hsIndepLd3      : allPcIndep hsLd3      = true := rfl
private theorem hsIndepCskInit  : allPcIndep hsCskInit  = true := rfl
private theorem hsIndepCskChk   : allPcIndep hsCskChk   = true := rfl
private theorem hsIndepCskNextA : allPcIndep hsCskNextA = true := rfl
private theorem hsIndepCskNextB : allPcIndep hsCskNextB = true := rfl

private theorem hsPresSt3      : regFilePreserved [] hsSt3Sym.res.st.regs = true := rfl
private theorem hsPresLd3      : regFilePreserved [.x10, .x11, .x12] hsLd3Sym.res.st.regs = true := rfl
private theorem hsPresCskInit  : regFilePreserved [.x5, .x7, .x15] hsCskInitSym.res.st.regs = true := rfl
private theorem hsPresCskChk   : regFilePreserved [] hsCskChkSym.res.st.regs = true := rfl
private theorem hsPresCskNextA : regFilePreserved [.x5, .x6, .x15] hsCskNextASym.res.st.regs = true := rfl
private theorem hsPresCskNextB : regFilePreserved [.x6, .x15] hsCskNextBSym.res.st.regs = true := rfl

private theorem hsMemLd3      : hsLd3Sym.res.st.mem = [] := rfl
private theorem hsMemCskInit  : hsCskInitSym.res.st.mem = [] := rfl
private theorem hsMemCskChk   : hsCskChkSym.res.st.mem = [] := rfl
private theorem hsMemCskNextA : hsCskNextASym.res.st.mem = [] := rfl
private theorem hsMemCskNextB : hsCskNextBSym.res.st.mem = [] := rfl

/-! ### Small Facts -/

theorem hs2_av {x : Word} (off : Nat) (hhi : x.toNat + 24 ≤ MEMORY_BYTES) (hal : x.toNat % 8 = 0)
    (hoff : off ≤ 16) (ho8 : off % 8 = 0) : accessValid (x + BitVec.ofNat 64 off) 8 = true := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hN : (x + BitVec.ofNat 64 off).toNat = x.toNat + off := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact bgsAccessValid8 (by rw [hN]; omega) (by rw [hN]; omega)

theorem hs2_add_add (hb a b c : Word) (h : a + b = c) : hb + a + b = hb + c := by
  rw [BitVec.add_assoc, h]

theorem hs2_narr_off (idx off : Nat) (hidx : idx < 200) (hoff : off ≤ 16) :
    (ADDR_NARR + BitVec.ofNat 64 (32 * idx) + BitVec.ofNat 64 off).toNat = 0x2000 + 32 * idx + off := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega

theorem hs2_narr_toNat (idx : Nat) (hidx : idx < 200) :
    (ADDR_NARR + BitVec.ofNat 64 (32 * idx)).toNat = 0x2000 + 32 * idx := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega

theorem hs2_narr_shift (idx : Nat) (hidx : idx < 200) :
    (BitVec.ofNat 64 idx <<< 5) + 0x2000#64 = ADDR_NARR + BitVec.ofNat 64 (32 * idx) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, ADDR_NARR, Nat.shiftLeft_eq]; omega

/-! ### `st3` and `cp3` -/

/-- `st3` (`sd a0..a2` to `[t0]`, `jalr t6`). -/
theorem hs2_st3_spec {image : Image} {hb : Word} (hc : CodeAt image hb HS2_HELPER)
    (s : MachineState) (hpc : s.pc = hb + 56#64) (dst v0 v1 v2 : Word)
    (h5 : s.getReg .x5 = dst) (h10 : s.getReg .x10 = v0) (h11 : s.getReg .x11 = v1) (h12 : s.getReg .x12 = v2)
    (hhi : dst.toNat + 24 ≤ MEMORY_BYTES) (hal : dst.toNat % 8 = 0) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = s.getReg .x31 &&& ~~~1#64 ∧
      (∀ r, t.getReg r = s.getReg r) ∧
      MemEqOutside [(dst.toNat, dst.toNat + 24)] s t ∧
      t.getMem dst = v0 ∧ t.getMem (dst + 8#64) = v1 ∧ t.getMem (dst + 16#64) = v2 := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hdN : ∀ off : Nat, off ≤ 16 → (dst + BitVec.ofNat 64 off).toNat = dst.toNat + off :=
    fun off ho => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hst := symRun_reloc hsSt3Sym hsIndepSt3 (CodeAt.sub hc 14 3 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, hsSt3Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [h5]
        refine ⟨?_, ?_, ?_⟩ <;>
          first
          | exact hs2_av 16 hhi hal (by omega) rfl
          | exact hs2_av 8 hhi hal (by omega) rfl
          | exact hs2_av 0 hhi hal (by omega) rfl)
  set u := hsSt3Sym.res.st.toState s (hsSt3Sym.res.pc.eval s + ((hb + 56#64) - 0x1000#64)) with hu
  have hupc : u.pc = hb + 68#64 := by
    rw [SymState.toState_pc]; dsimp only [hsSt3Sym.res, E.eval]
    exact bv_reloc_off hb 56#64 0x100c#64 68#64 (by decide)
  have hur : ∀ r, u.getReg r = s.getReg r := fun r => regsPreserved_of_sym hsPresSt3 s _ r (by simp)
  have hne := sg_bv_add_ne dst
  have hum : MemEqOutside [(dst.toNat, dst.toNat + 24)] s u := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hsSt3Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval]; rw [h5]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (
        dsimp only at h
        (first | rw [hdN 16 (by omega)] at h | rw [hdN 8 (by omega)] at h
               | rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, hdN 0 (by omega)] at h)
        omega))
  have hj := Steps.of_jr' (rs := .x31) (by rw [CodeAt.fetch_at hc 17 0x000f8067#32 rfl u (by rw [hupc])]; rfl)
  refine ⟨_, Steps.of_eq (hst.trans hj) (by dsimp only [hsSt3Sym.res]) (by dsimp only [hsSt3Sym.res]),
    by dsimp only [MachineState.setPC]; rw [hur], fun r => by rw [MachineState.getReg_setPC, hur],
    fun a ha => by rw [MachineState.getMem_setPC]; exact hum a ha, ?_, ?_, ?_⟩
  · rw [MachineState.getMem_setPC, SymState.toState_getMem]; dsimp only [hsSt3Sym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [h5]; have h := hne 0#64 16#64 (by decide); simpa using h),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [h5]; have h := hne 0#64 8#64 (by decide); simpa using h),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [h5, BitVec.add_zero])]
    dsimp only [E.eval]; exact h10
  · rw [MachineState.getMem_setPC, SymState.toState_getMem]; dsimp only [hsSt3Sym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [h5]; exact hne 8#64 16#64 (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [h5])]
    dsimp only [E.eval]; exact h11
  · rw [MachineState.getMem_setPC, SymState.toState_getMem]; dsimp only [hsSt3Sym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [h5])]
    dsimp only [E.eval]; exact h12

/-- `st3` storing a node held in `a0..a2`. -/
theorem hs2_st3_node {image : Image} {hb : Word} (hc : CodeAt image hb HS2_HELPER)
    (s : MachineState) (hpc : s.pc = hb + 56#64) (dst : Word) (nd : Node)
    (h5 : s.getReg .x5 = dst) (h10 : s.getReg .x10 = nodeLo0 nd) (h11 : s.getReg .x11 = nodeLo1 nd)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd))
    (hhi : dst.toNat + 24 ≤ MEMORY_BYTES) (hal : dst.toNat % 8 = 0) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = s.getReg .x31 &&& ~~~1#64 ∧
      (∀ r, t.getReg r = s.getReg r) ∧
      MemEqOutside [(dst.toNat, dst.toNat + 24)] s t ∧ NodeAt t dst nd := by
  obtain ⟨t, hst, hpc', hr, hm, h0, h8, h16⟩ := hs2_st3_spec hc s hpc dst _ _ _ h5 h10 h11 h12 hhi hal
  exact ⟨t, hst, hpc', hr, hm, h0, h8, h16⟩

/-- `cp3` (`ld a0..a2` from `[t1]`, then `st3`). -/
theorem hs2_cp3_spec {image : Image} {hb : Word} (hc : CodeAt image hb HS2_HELPER)
    (s : MachineState) (hpc : s.pc = hb + 44#64) (srcA dst v0 v1 v2 : Word)
    (h5 : s.getReg .x5 = dst) (h6 : s.getReg .x6 = srcA)
    (hm0 : s.getMem srcA = v0) (hm8 : s.getMem (srcA + 8#64) = v1) (hm16 : s.getMem (srcA + 16#64) = v2)
    (hsHi : srcA.toNat + 24 ≤ MEMORY_BYTES) (hsAl : srcA.toNat % 8 = 0)
    (hdHi : dst.toNat + 24 ≤ MEMORY_BYTES) (hdAl : dst.toNat % 8 = 0) :
    ∃ t, Steps image s 7 7 t ∧ t.pc = s.getReg .x31 &&& ~~~1#64 ∧
      RegsPreserved [.x10, .x11, .x12] s t ∧
      t.getReg .x10 = v0 ∧ t.getReg .x11 = v1 ∧ t.getReg .x12 = v2 ∧
      MemEqOutside [(dst.toNat, dst.toNat + 24)] s t ∧
      t.getMem dst = v0 ∧ t.getMem (dst + 8#64) = v1 ∧ t.getMem (dst + 16#64) = v2 := by
  have hst := symRun_reloc hsLd3Sym hsIndepLd3 (CodeAt.sub hc 11 3 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, hsLd3Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [h6]
        refine ⟨?_, ?_, ?_⟩ <;>
          first
          | exact hs2_av 16 hsHi hsAl (by omega) rfl
          | exact hs2_av 8 hsHi hsAl (by omega) rfl
          | exact hs2_av 0 hsHi hsAl (by omega) rfl)
  set u := hsLd3Sym.res.st.toState s (hsLd3Sym.res.pc.eval s + ((hb + 44#64) - 0x1000#64)) with hu
  have hupc : u.pc = hb + 56#64 := by
    rw [SymState.toState_pc]; dsimp only [hsLd3Sym.res, E.eval]
    exact bv_reloc_off hb 44#64 0x100c#64 56#64 (by decide)
  have hupr : RegsPreserved [.x10, .x11, .x12] s u := regsPreserved_of_sym hsPresLd3 s _
  have hum : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil hsMemLd3 s _
  have hu10 : u.getReg .x10 = v0 := by
    rw [SymState.toState_getReg]; dsimp only [hsLd3Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [h6]; first | exact hm0 | (rw [BitVec.add_zero]; exact hm0)
  have hu11 : u.getReg .x11 = v1 := by
    rw [SymState.toState_getReg]; dsimp only [hsLd3Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [h6]; exact hm8
  have hu12 : u.getReg .x12 = v2 := by
    rw [SymState.toState_getReg]; dsimp only [hsLd3Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [h6]; exact hm16
  obtain ⟨t, hst2, htpc, htr, htm, ht0, ht8, ht16⟩ :=
    hs2_st3_spec hc u hupc dst v0 v1 v2 ((hupr .x5 (by simp)).trans h5) hu10 hu11 hu12 hdHi hdAl
  refine ⟨t, Steps.of_eq (hst.trans hst2) (by dsimp only [hsLd3Sym.res]) (by dsimp only [hsLd3Sym.res]),
    by rw [htpc, hupr .x31 (by simp)], fun r hr => by rw [htr, hupr r hr],
    by rw [htr, hu10], by rw [htr, hu11], by rw [htr, hu12],
    fun a ha => by rw [htm a ha, hum a], ht0, ht8, ht16⟩

/-- `cp3` copying a node. -/
theorem hs2_cp3_node {image : Image} {hb : Word} (hc : CodeAt image hb HS2_HELPER)
    (s : MachineState) (hpc : s.pc = hb + 44#64) (srcA dst : Word) (nd : Node)
    (h5 : s.getReg .x5 = dst) (h6 : s.getReg .x6 = srcA) (hnd : NodeAt s srcA nd)
    (hsHi : srcA.toNat + 24 ≤ MEMORY_BYTES) (hsAl : srcA.toNat % 8 = 0)
    (hdHi : dst.toNat + 24 ≤ MEMORY_BYTES) (hdAl : dst.toNat % 8 = 0) :
    ∃ t, Steps image s 7 7 t ∧ t.pc = s.getReg .x31 &&& ~~~1#64 ∧
      RegsPreserved [.x10, .x11, .x12] s t ∧
      t.getReg .x10 = nodeLo0 nd ∧ t.getReg .x11 = nodeLo1 nd ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd) ∧
      MemEqOutside [(dst.toNat, dst.toNat + 24)] s t ∧ NodeAt t dst nd := by
  obtain ⟨t, hst, htpc, htr, h10, h11, h12, htm, h0, h8, h16⟩ :=
    hs2_cp3_spec hc s hpc srcA dst _ _ _ h5 h6 hnd.1 hnd.2.1 hnd.2.2 hsHi hsAl hdHi hdAl
  exact ⟨t, hst, htpc, htr, h10, h11, h12, htm, h0, h8, h16⟩

/-! ### `csk` -/

theorem hs2_csk_loop {image : Image} {hb : Word} (hc : CodeAt image hb HS2_HELPER)
    (hhb : hb.toNat % 4 = 0) (hhb2 : hb.toNat + 72 < 2 ^ 64)
    (nodes : List Node) (src : Word) (dstIdx skip cnt : Nat)
    (hlen : nodes.length = cnt) (hdst : dstIdx + cnt ≤ 200)
    (hsrcAl : src.toNat % 8 = 0) (hsrcHi : src.toNat + 32 * cnt ≤ MEMORY_BYTES)
    (hsrcFar : 0x2000 + 32 * (dstIdx + cnt) ≤ src.toNat) (hskip : skip < 2 ^ 32) :
    ∀ (rem c : Nat), c + rem = cnt → 0 < rem →
      ∀ (s : MachineState),
        s.pc = hb + 16#64 →
        s.getReg .x5 = ADDR_NARR + BitVec.ofNat 64 (32 * (dstIdx + (splitPrefix nodes skip c).length)) →
        s.getReg .x6 = src + BitVec.ofNat 64 (32 * c) →
        s.getReg .x13 = BitVec.ofNat 64 skip →
        s.getReg .x14 = BitVec.ofNat 64 cnt →
        s.getReg .x15 = BitVec.ofNat 64 c →
        NodeArrayAt s src cnt nodes →
        NodeArrayAt s (ADDR_NARR + BitVec.ofNat 64 (32 * dstIdx)) (splitPrefix nodes skip c).length
          (splitPrefix nodes skip c) →
        ∃ st t,
          Steps image s st st t ∧ st ≤ 13 * rem ∧
          t.pc = hb + 40#64 ∧
          RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x15, .x31] s t ∧
          MemEqOutside [(0x2000 + 32 * (dstIdx + (splitPrefix nodes skip c).length),
                         0x2000 + 32 * (dstIdx + (splitPrefix nodes skip cnt).length) - 8)] s t ∧
          NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * dstIdx)) (splitPrefix nodes skip cnt).length
            (splitPrefix nodes skip cnt) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  intro rem
  induction rem with
  | zero => intro c _ hpos; omega
  | succ rem' ih =>
    intro c hsum _ s hpc h5 h6 h13 h14 h15 hsrc hacc
    have hcLt : c < cnt := by omega
    have hlenCle : (splitPrefix nodes skip c).length ≤ c := splitPrefix_length_le (by omega)
    have hlenCntLe : (splitPrefix nodes skip cnt).length ≤ cnt := splitPrefix_length_le (by omega)
    have hmonoC1 : (splitPrefix nodes skip c).length ≤ (splitPrefix nodes skip (c + 1)).length :=
      splitPrefix_length_mono (by omega) (by omega)
    have hmono1Cnt : (splitPrefix nodes skip (c + 1)).length ≤ (splitPrefix nodes skip cnt).length :=
      splitPrefix_length_mono (by omega) (by omega)
    have hstChk := symRun_reloc hsCskChkSym hsIndepCskChk (CodeAt.sub hc 4 1 (by decide)) s hpc (by trivial)
    set s1 := hsCskChkSym.res.st.toState s (hsCskChkSym.res.pc.eval s + ((hb + 16#64) - 0x1000#64))
    have hs1r : ∀ r, s1.getReg r = s.getReg r := fun r => regsPreserved_of_sym hsPresCskChk s _ r (by simp)
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hsMemCskChk s _
    have hc1_bv : BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    -- Finish from the loop test (`bltu a5, a4`) at `sN`.
    have hfin : ∀ (sN : MachineState) (stN : Nat),
        Steps image s stN stN sN → stN ≤ 13 →
        sN.pc = hb + (if rem' = 0 then 40#64 else 16#64) →
        RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x15, .x31] s sN →
        MemEqOutside [(0x2000 + 32 * (dstIdx + (splitPrefix nodes skip c).length),
                       0x2000 + 32 * (dstIdx + (splitPrefix nodes skip cnt).length) - 8)] s sN →
        sN.getReg .x5 = ADDR_NARR + BitVec.ofNat 64 (32 * (dstIdx + (splitPrefix nodes skip (c + 1)).length)) →
        sN.getReg .x6 = src + BitVec.ofNat 64 (32 * (c + 1)) →
        sN.getReg .x15 = BitVec.ofNat 64 (c + 1) →
        NodeArrayAt sN src cnt nodes →
        NodeArrayAt sN (ADDR_NARR + BitVec.ofNat 64 (32 * dstIdx)) (splitPrefix nodes skip (c + 1)).length
          (splitPrefix nodes skip (c + 1)) →
        ∃ st t,
          Steps image s st st t ∧ st ≤ 13 * (rem' + 1) ∧
          t.pc = hb + 40#64 ∧
          RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x15, .x31] s t ∧
          MemEqOutside [(0x2000 + 32 * (dstIdx + (splitPrefix nodes skip c).length),
                         0x2000 + 32 * (dstIdx + (splitPrefix nodes skip cnt).length) - 8)] s t ∧
          NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * dstIdx)) (splitPrefix nodes skip cnt).length
            (splitPrefix nodes skip cnt) := by
      intro sN stN hstN hstNle hpcN hprN hmN h5N h6N h15N hsrcN haccN
      by_cases hr0 : rem' = 0
      · have hc1 : c + 1 = cnt := by omega
        rw [hc1] at haccN
        exact ⟨stN, sN, hstN, by omega, by rw [hpcN, if_pos hr0], hprN, hmN, haccN⟩
      · obtain ⟨stR, t, hstR, hstRle, htpc, htpr, htm, htArr⟩ :=
          ih (c + 1) (by omega) (by omega) sN (by rw [hpcN, if_neg hr0]) h5N h6N
            ((hprN .x13 (by simp)).trans h13) ((hprN .x14 (by simp)).trans h14) h15N hsrcN haccN
        refine ⟨stN + stR, t, hstN.trans hstR, by omega, htpc, hprN.sgComp htpr, ?_, htArr⟩
        exact hmN.trans (htm.sgWeaken (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
          exact ⟨_, List.mem_cons_self .., by dsimp only; omega, le_rfl⟩))
    by_cases hEq : c = skip
    · -- Skip: `beq` taken, `t1 += 32`, `a5 += 1`
      have hs1pc : s1.pc = hb + 28#64 := by
        rw [SymState.toState_pc]; dsimp only [hsCskChkSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [h15, h13, hEq]; simp)]
        dsimp only [E.eval]; exact bv_reloc_off hb 16#64 0x100c#64 28#64 (by decide)
      have hstB := symRun_reloc hsCskNextBSym hsIndepCskNextB (CodeAt.sub hc 7 3 (by decide)) s1 hs1pc (by trivial)
      set s2 := hsCskNextBSym.res.st.toState s1 (hsCskNextBSym.res.pc.eval s1 + ((hb + 28#64) - 0x1000#64))
      have hs2pr : RegsPreserved [.x6, .x15] s1 s2 := regsPreserved_of_sym hsPresCskNextB s1 _
      have hs2m : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil hsMemCskNextB s1 _
      have hs2pc : s2.pc = hb + (if rem' = 0 then 40#64 else 16#64) := by
        rw [SymState.toState_pc]; dsimp only [hsCskNextBSym.res]
        by_cases hr0 : rem' = 0
        · rw [if_pos hr0, sgEval_ite_false (by
            dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs1r, hs1r, h15, h14, hc1_bv]
            simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : c + 1 < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : cnt < 2 ^ 64)]; omega)]
          dsimp only [E.eval]; exact bv_reloc_off hb 28#64 0x100c#64 40#64 (by decide)
        · rw [if_neg hr0, sgEval_ite_true (by
            dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs1r, hs1r, h15, h14, hc1_bv]
            simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : c + 1 < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : cnt < 2 ^ 64)]; omega)]
          dsimp only [E.eval]; exact bv_reloc_off hb 28#64 0x0ff4#64 16#64 (by decide)
      have hspEq : splitPrefix nodes skip (c + 1) = splitPrefix nodes skip c := by
        rw [splitPrefix_succ (by omega), if_pos hEq]
      have hm2 : ∀ a, s2.getMem a = s.getMem a := fun a => (hs2m a).trans (hs1m a)
      exact hfin s2 4
        (Steps.of_eq (hstChk.trans hstB) (by dsimp only [hsCskChkSym.res, hsCskNextBSym.res])
          (by dsimp only [hsCskChkSym.res, hsCskNextBSym.res])) (by omega) hs2pc
        ((show RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x15, .x31] s s1 from fun r _ => hs1r r).sgComp
          (hs2pr.sgWeaken (by decide)))
        (fun a _ => hm2 a)
        (by rw [hspEq, hs2pr .x5 (by simp), hs1r, h5])
        (by rw [SymState.toState_getReg]; dsimp only [hsCskNextBSym.res, RegFile.get, E.eval, BinOp.eval]
            rw [hs1r, h6, BitVec.add_assoc, bv_ofNat_add, show 32 * c + 32 = 32 * (c + 1) by omega])
        (by rw [SymState.toState_getReg]; dsimp only [hsCskNextBSym.res, RegFile.get, E.eval, BinOp.eval]
            rw [hs1r, h15, hc1_bv])
        (hsrc.of_memEqOutside (ranges := []) (fun a _ => hm2 a) (by omega) (by simp))
        (by rw [hspEq]; exact hacc.of_memEqOutside (ranges := []) (fun a _ => hm2 a)
              (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega) (by simp))
    · -- Copy: `jal t6, cp3`, then `t0 += 32`, `t1 += 32`, `a5 += 1`
      have hne_bv : BitVec.ofNat 64 c ≠ BitVec.ofNat 64 skip := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact hEq this
      have hs1pc : s1.pc = hb + 20#64 := by
        rw [SymState.toState_pc]; dsimp only [hsCskChkSym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [h15, h13]; simp [hne_bv])]
        dsimp only [E.eval]; exact bv_reloc_off hb 16#64 0x1004#64 20#64 (by decide)
      have hjal := Steps.of_jal' (rd := .x31) (off := 0x18#21)
        (by rw [CodeAt.fetch_at hc 5 0x01800fef#32 rfl s1 (by rw [hs1pc])]; rfl)
      set wLen := (splitPrefix nodes skip c).length with hwLen
      have hspSucc : splitPrefix nodes skip (c + 1) = splitPrefix nodes skip c ++ [nodes.getD c 0] := by
        rw [splitPrefix_succ (by omega), if_neg hEq]
      have hlenSucc : (splitPrefix nodes skip (c + 1)).length = wLen + 1 := by
        rw [hspSucc, List.length_append, List.length_singleton]
      have hwLt : wLen + 1 ≤ cnt := by omega
      set dst := ADDR_NARR + BitVec.ofNat 64 (32 * (dstIdx + wLen)) with hdst_def
      have hdstN : dst.toNat = 0x2000 + 32 * (dstIdx + wLen) := hs2_narr_toNat _ (by omega)
      have hsrcCN : (src + BitVec.ofNat 64 (32 * c)).toNat = src.toNat + 32 * c := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      set s1j := (s1.setReg .x31 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x18#21) with hs1j
      have hs1jpc : s1j.pc = hb + 44#64 := by
        dsimp only [s1j, MachineState.setPC]; rw [hs1pc]; exact hs2_add_add hb _ _ _ (by decide)
      have hs1j31 : s1j.getReg .x31 = hb + 24#64 := by
        dsimp only [s1j]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1pc]
        exact hs2_add_add hb _ _ _ (by decide)
      have hs1jr : ∀ r, r ≠ .x31 → s1j.getReg r = s.getReg r := fun r hr => by
        dsimp only [s1j]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr), hs1r]
      have hs1jm : ∀ a, s1j.getMem a = s.getMem a := fun a => by
        dsimp only [s1j]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs1m]
      have hndSrc := hsrc.2 c hcLt
      obtain ⟨s2, hstCp, hs2pc, hs2pr, _, _, _, hs2m, hndDst⟩ :=
        hs2_cp3_node hc s1j hs1jpc (src + BitVec.ofNat 64 (32 * c)) dst (nodes.getD c 0)
          ((hs1jr .x5 (by decide)).trans h5) ((hs1jr .x6 (by decide)).trans h6)
          ⟨(hs1jm _).trans hndSrc.1, (hs1jm _).trans hndSrc.2.1, (hs1jm _).trans hndSrc.2.2⟩
          (by rw [hsrcCN]; omega) (by rw [hsrcCN]; omega) (by rw [hdstN]; omega) (by rw [hdstN]; omega)
      have hs2pc' : s2.pc = hb + 24#64 := by
        rw [hs2pc, hs1j31]; apply bv_and_not_one_of_even
        rw [BitVec.toNat_add, show (24#64 : Word).toNat = 24 from rfl,
          Nat.mod_eq_of_lt (show hb.toNat + 24 < 2 ^ 64 by omega)]; omega
      have hstA := symRun_reloc hsCskNextASym hsIndepCskNextA (CodeAt.sub hc 6 4 (by decide)) s2 hs2pc' (by trivial)
      set s3 := hsCskNextASym.res.st.toState s2 (hsCskNextASym.res.pc.eval s2 + ((hb + 24#64) - 0x1000#64))
      have hs3pr : RegsPreserved [.x5, .x6, .x15] s2 s3 := regsPreserved_of_sym hsPresCskNextA s2 _
      have hs3m : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil hsMemCskNextA s2 _
      have hs2r : ∀ r, r ∉ [.x10, .x11, .x12, .x31] → s2.getReg r = s.getReg r := fun r hr => by
        rw [hs2pr r (by revert hr; cases r <;> decide)]
        exact hs1jr r (by revert hr; cases r <;> decide)
      have hs3pc : s3.pc = hb + (if rem' = 0 then 40#64 else 16#64) := by
        rw [SymState.toState_pc]; dsimp only [hsCskNextASym.res]
        by_cases hr0 : rem' = 0
        · rw [if_pos hr0, sgEval_ite_false (by
            dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2r .x15 (by decide), hs2r .x14 (by decide), h15, h14, hc1_bv]
            simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : c + 1 < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : cnt < 2 ^ 64)]; omega)]
          dsimp only [E.eval]; exact bv_reloc_off hb 24#64 0x1010#64 40#64 (by decide)
        · rw [if_neg hr0, sgEval_ite_true (by
            dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2r .x15 (by decide), hs2r .x14 (by decide), h15, h14, hc1_bv]
            simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : c + 1 < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : cnt < 2 ^ 64)]; omega)]
          dsimp only [E.eval]; exact bv_reloc_off hb 24#64 0x0ff8#64 16#64 (by decide)
      have hm3 : MemEqOutside [(dst.toNat, dst.toNat + 24)] s s3 := fun a ha => by
        rw [hs3m a, hs2m a ha, hs1jm a]
      have hacc3 : NodeArrayAt s3 (ADDR_NARR + BitVec.ofNat 64 (32 * dstIdx)) (wLen + 1)
          (splitPrefix nodes skip c ++ [nodes.getD c 0]) :=
        nodeArrayAt_append
          (hacc.of_memEqOutside hm3 (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega)
            (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; right; dsimp only
              rw [hdstN]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega))
          (nodeArrayAt_singleton (by
            rw [BitVec.add_assoc, bv_ofNat_add, show 32 * dstIdx + 32 * wLen = 32 * (dstIdx + wLen) by omega]
            exact hndDst.of_memEqOutside (ranges := []) (fun a _ => hs3m a) (by simp) (by simp) (by simp)))
      exact hfin s3 13
        (Steps.of_eq (((hstChk.trans hjal).trans hstCp).trans hstA)
          (by dsimp only [hsCskChkSym.res, hsCskNextASym.res]) (by dsimp only [hsCskChkSym.res, hsCskNextASym.res]))
        le_rfl hs3pc
        (fun r hr => by
          rw [hs3pr r (by revert hr; cases r <;> decide)]
          exact hs2r r (by revert hr; cases r <;> decide))
        (hm3.sgWeaken (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
          exact ⟨_, List.mem_cons_self .., by dsimp only; omega, by dsimp only; omega⟩))
        (by rw [SymState.toState_getReg]; dsimp only [hsCskNextASym.res, RegFile.get, E.eval, BinOp.eval]
            rw [hs2r .x5 (by decide), h5, hlenSucc, BitVec.add_assoc, bv_ofNat_add,
              show 32 * (dstIdx + wLen) + 32 = 32 * (dstIdx + (wLen + 1)) by omega])
        (by rw [SymState.toState_getReg]; dsimp only [hsCskNextASym.res, RegFile.get, E.eval, BinOp.eval]
            rw [hs2r .x6 (by decide), h6, BitVec.add_assoc, bv_ofNat_add, show 32 * c + 32 = 32 * (c + 1) by omega])
        (by rw [SymState.toState_getReg]; dsimp only [hsCskNextASym.res, RegFile.get, E.eval, BinOp.eval]
            rw [hs2r .x15 (by decide), h15, hc1_bv])
        (hsrc.of_memEqOutside hm3 (by omega)
          (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; left; dsimp only; omega))
        (by rw [hlenSucc, hspSucc]; exact hacc3)

/-- `csk` (`t0 = dstIdx`, `t1 = src`, `a3 = skip`, `a4 = cnt`, link `t5`): stores
`splitPrefix nodes skip cnt` at `NARR[dstIdx ..]`. -/
theorem hs2_csk_spec {image : Image} {hb : Word} (hc : CodeAt image hb HS2_HELPER)
    (hhb : hb.toNat % 4 = 0) (hhb2 : hb.toNat + 72 < 2 ^ 64)
    (nodes : List Node) (src : Word) (dstIdx skip cnt : Nat)
    (hlen : nodes.length = cnt) (hcnt1 : 1 ≤ cnt) (hdst : dstIdx + cnt ≤ 200)
    (hsrcAl : src.toNat % 8 = 0) (hsrcHi : src.toNat + 32 * cnt ≤ MEMORY_BYTES)
    (hsrcFar : 0x2000 + 32 * (dstIdx + cnt) ≤ src.toNat) (hskip : skip < 2 ^ 32)
    (s : MachineState) (hpc : s.pc = hb)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 dstIdx) (h6 : s.getReg .x6 = src)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 skip) (h14 : s.getReg .x14 = BitVec.ofNat 64 cnt)
    (hsrc : NodeArrayAt s src cnt nodes) :
    ∃ st t, Steps image s st st t ∧ st ≤ 5 + 13 * cnt ∧
      t.pc = s.getReg .x30 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x15, .x31] s t ∧
      MemEqOutside [(0x2000 + 32 * dstIdx,
                     0x2000 + 32 * (dstIdx + (splitPrefix nodes skip cnt).length) - 8)] s t ∧
      NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * dstIdx)) (splitPrefix nodes skip cnt).length
        (splitPrefix nodes skip cnt) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hpc0 : s.pc = hb + BitVec.ofNat 64 (4 * 0) := by rw [hpc]; simp
  have hstI := symRun_reloc hsCskInitSym hsIndepCskInit (CodeAt.sub hc 0 4 (by decide)) s hpc0 (by trivial)
  set s1 := hsCskInitSym.res.st.toState s (hsCskInitSym.res.pc.eval s + ((hb + BitVec.ofNat 64 (4 * 0)) - 0x1000#64))
  have hs1pc : s1.pc = hb + 16#64 := by
    rw [SymState.toState_pc]; dsimp only [hsCskInitSym.res, E.eval]
    exact bv_reloc_off hb _ 0x1010#64 16#64 (by decide)
  have hs1pr : RegsPreserved [.x5, .x7, .x15] s s1 := regsPreserved_of_sym hsPresCskInit s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hsMemCskInit s _
  obtain ⟨stL, t, hstL, hstLle, htpc, htpr, htm, htArr⟩ :=
    hs2_csk_loop hc hhb hhb2 nodes src dstIdx skip cnt hlen hdst hsrcAl hsrcHi hsrcFar hskip cnt 0
      (by omega) (by omega) s1 hs1pc
      (by rw [splitPrefix_zero, List.length_nil, Nat.add_zero, SymState.toState_getReg]
          dsimp only [hsCskInitSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [sg_sh_5, h5]
          first
          | exact hs2_narr_shift dstIdx (by omega)
          | (rw [BitVec.add_comm]; exact hs2_narr_shift dstIdx (by omega)))
      (by rw [hs1pr .x6 (by simp), h6]; simp)
      ((hs1pr .x13 (by simp)).trans h13) ((hs1pr .x14 (by simp)).trans h14)
      (by rw [SymState.toState_getReg]; rfl)
      (hsrc.of_memEqOutside (ranges := []) (fun a _ => hs1m a) (by omega) (by simp))
      (by rw [splitPrefix_zero]; exact nodeArrayAt_nil _ _)
  have hlenle : (splitPrefix nodes skip cnt).length ≤ cnt := splitPrefix_length_le (by omega)
  have hj := Steps.of_jr' (rs := .x30) (by rw [CodeAt.fetch_at hc 10 0x000f0067#32 rfl t (by rw [htpc])]; rfl)
  refine ⟨4 + (stL + 1), _, Steps.of_eq (hstI.trans (hstL.trans hj))
      (by dsimp only [hsCskInitSym.res]) (by dsimp only [hsCskInitSym.res]),
    by omega,
    by dsimp only [MachineState.setPC]; rw [htpr .x30 (by simp), hs1pr .x30 (by simp)],
    fun r hr => by
      rw [MachineState.getReg_setPC, htpr r (by revert hr; cases r <;> decide),
        hs1pr r (by revert hr; cases r <;> decide)],
    fun a ha => by
      rw [MachineState.getMem_setPC, htm a (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
        have h0 := ha _ (List.mem_cons_self ..); simp only [splitPrefix_zero, List.length_nil, Nat.add_zero]
        exact h0), hs1m a],
    htArr.of_memEqOutside (ranges := []) (fun a _ => MachineState.getMem_setPC ..)
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega) (by simp)⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgHs2Code
