-- Modified 2026-12-19 (Yukon, VM keygen): merged module of the VM-hosted keygen proof (S54Kg); parts are kept in their original order, each in its own section.
import ShrincsGolfCandidate.Match.Machine.S54KgBase
import ShrincsGolfCandidate.Match.Machine.SrChain
import ShrincsGolfCandidate.Match.Machine.SrLazyTree
import ShrincsGolfCandidate.Match.Machine.SrBatchNeed
import ShrincsGolfCandidate.Match.Machine.SrTopBlk
import ShrincsGolfCandidate.Match.Machine.SrSum
import ShrincsGolfCandidate.Match.SkelScheme
import ShrincsGolfCandidate.Match.ProgramSearchDefs
import ShrincsGolfCandidate.Match.BudHard
import ShrincsGolfCandidate.Match.Machine.SrTopMain

/-! ## Formerly module `ShrincsGolfCandidate.Match.Machine.S54KgSrPreds` -/
section
set_option Elab.async false

/-!
# S = 2,754 Keygen Search Table, Ownership, and Invariants (`S54KgSrPreds.lean`)

Provides the `S54TabOK` layout proof for `s54T` (`[0x5b8000, 0xddf000)` < `VM_LO = 0xf80000`,
exact modulus `mMod 3 4 = 36` at depth 4, unpacked depth 7 with `cap = 13` for `206 ≤ i < 256`),
plus the modular bucket predicates `S54Bkts`, `S54NodeL`, `S54LazyAt`, `S54NodeD`, `S54UseB`,
`S54Own`, `S54Same`, `S54Keep`, `S54ChgB`, and pure tree/twin/selection lemmas (`s54_lazy_push`,
`s54_cap_room`, `s54_lazy_init`, `s54_twins_iff`, `s54_small_of`, `S54Sel2`, `S54AtE`, `s54T_fits`).
-/

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

/-! ### 1. `s54T` Parameters & Disjointness -/

abbrev S54_TAB_LO : Nat := 0x5b8000
abbrev S54_TAB_HI : Nat := 0xddf000
abbrev S54_ENT_HI : Nat := 0x58c000
abbrev S54_SP_F : Nat := KG_SP69 - 144

def s54W (d j : Nat) : Word := s54MsWords.getD (8 * d + j) 0
def s54N (d j : Nat) : Nat := (s54W d j).toNat
def s54H (d : Nat) : Nat := min (2 ^ (d + 1)) 824

def s54Mod (i : Nat) : Nat := if i < 206 then mMod 3 i.log2 else 1
def s54Sh (i : Nat) : Nat := s54N i.log2 5
def s54Alloc (i : Nat) : Nat := 2 ^ (s54Sh i - 3)
def s54Cap (i : Nat) : Nat := if 206 ≤ i ∧ i < 256 then 13 else s54N i.log2 2

def s54E (d : Nat) : Nat := (s54N d 1 * 2 ^ d + s54N d 0) % 2 ^ 64
def s54L (d : Nat) : Nat := (2 ^ d * 2 ^ s54N d 5 + s54N d 4) % 2 ^ 64
def s54U (d : Nat) : Nat := (2 ^ d * 2 ^ s54N d 5 + s54N d 7) % 2 ^ 64

def s54T (nds : List (List Node)) : Tab where
  tip0 := 412
  extra := 8
  R := 5
  few := false
  w d j := if d = 9 ∧ j = 6 then msWords.getD (msOffset 3 + (8 * 9 + 6)) 0 else s54W d j
  eb i := s54E i.log2 + (i - 2 ^ i.log2) * s54N i.log2 1
  lb i := s54L i.log2 + (i - 2 ^ i.log2) * 2 ^ s54N i.log2 5
  ub i := s54U i.log2 + (i - 2 ^ i.log2) * 2 ^ s54N i.log2 5
  bt i := s54Mod i
  cap i := s54Cap i
  F := S54_SP_F
  tb := KG_SP69
  hp := 0x50000
  x2 := 0#64
  inputs := { ends := nds }

structure S54RowP (d : Nat) : Prop where
  sh_lo : 3 ≤ s54N d 5
  sh_hi : s54N d 5 < 64
  cap1 : 1 ≤ s54N d 2
  cap2 : s54N d 2 ≤ 11264
  cap4 : 2 ≤ d → 2 * s54N d 2 ≤ 6144
  room : 2 ^ d < 412 → 48 * s54N d 2 ≤ s54N d 1
  roomT : 120 ≤ s54N d 1
  mod1 : 1 ≤ mMod 3 d
  mod_alloc : mMod 3 d ≤ 2 ^ (s54N d 5 - 3)
  mod_20 : mMod 3 d ≤ 2 ^ 20
  al1 : s54N d 1 % 8 = 0
  al2 : s54E d % 8 = 0
  al4 : s54L d % 8 = 0
  al5 : s54U d % 8 = 0
  e0 : 0x190000 ≤ s54E d
  e1 : s54E d + (s54H d - 2 ^ d) * s54N d 1 ≤ S54_ENT_HI
  l0 : S54_TAB_LO ≤ s54L d
  lu : s54L d ≤ s54U d
  u1 : s54U d + (s54H d - 2 ^ d) * 2 ^ s54N d 5 ≤ S54_TAB_HI
  one : d = 1 → s54U d = s54L d
  two : 2 ≤ d → s54L d + (s54H d - 2 ^ d) * 2 ^ s54N d 5 ≤ s54U d
  w3_eq : d < 8 → s54N d 3 = mMod 3 d + (if mMod 3 d = 36 then 16 * 2 ^ 32 else 0)

theorem s54RowP_iff (d : Nat) : S54RowP d ↔
    (3 ≤ s54N d 5 ∧ s54N d 5 < 64 ∧ 1 ≤ s54N d 2 ∧ s54N d 2 ≤ 11264 ∧ (2 ≤ d → 2 * s54N d 2 ≤ 6144) ∧
     (2 ^ d < 412 → 48 * s54N d 2 ≤ s54N d 1) ∧ 120 ≤ s54N d 1 ∧ 1 ≤ mMod 3 d ∧
     mMod 3 d ≤ 2 ^ (s54N d 5 - 3) ∧ mMod 3 d ≤ 2 ^ 20 ∧ s54N d 1 % 8 = 0 ∧ s54E d % 8 = 0 ∧
     s54L d % 8 = 0 ∧ s54U d % 8 = 0 ∧ 0x190000 ≤ s54E d ∧
     s54E d + (s54H d - 2 ^ d) * s54N d 1 ≤ S54_ENT_HI ∧ S54_TAB_LO ≤ s54L d ∧
     s54L d ≤ s54U d ∧ s54U d + (s54H d - 2 ^ d) * 2 ^ s54N d 5 ≤ S54_TAB_HI ∧
     (d = 1 → s54U d = s54L d) ∧ (2 ≤ d → s54L d + (s54H d - 2 ^ d) * 2 ^ s54N d 5 ≤ s54U d) ∧
     (d < 8 → s54N d 3 = mMod 3 d + (if mMod 3 d = 36 then 16 * 2 ^ 32 else 0))) :=
  ⟨fun ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,b1,b2,b3,b4,b5,b6,b7,b8,b9,c1,c2,c3⟩ =>
    ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,b1,b2,b3,b4,b5,b6,b7,b8,b9,c1,c2,c3⟩,
   fun ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,b1,b2,b3,b4,b5,b6,b7,b8,b9,c1,c2,c3⟩ =>
    ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,b1,b2,b3,b4,b5,b6,b7,b8,b9,c1,c2,c3⟩⟩

instance (d : Nat) : Decidable (S54RowP d) := decidable_of_iff _ (s54RowP_iff d).symm

theorem s54_rows_ok : ∀ d < 10, 1 ≤ d → S54RowP d := by decide +kernel

def S54RowQ (d' d : Nat) : Prop :=
  1 ≤ d → d < d' → d' < 10 →
    s54E d + (s54H d - 2 ^ d) * s54N d 1 ≤ s54E d' ∧
    s54U d + (s54H d - 2 ^ d) * 2 ^ s54N d 5 ≤ s54L d'
instance (d' d : Nat) : Decidable (S54RowQ d' d) := by unfold S54RowQ; infer_instance
theorem s54_rows_apart : ∀ d' < 10, ∀ d < 10, S54RowQ d' d := by decide +kernel

theorem s54_nodeRow {i : Nat} (hi : 2 ≤ i ∧ i < 824) :
    S54RowP i.log2 ∧ 1 ≤ i.log2 ∧ i.log2 < 10 ∧ 2 ^ i.log2 ≤ i ∧ i < s54H i.log2 := by
  have h1 := Nat.log2_self_le (by omega : i ≠ 0)
  have h2 : i < 2 ^ (i.log2 + 1) := Nat.lt_log2_self
  have h4 : i.log2 < 10 := (Nat.log2_lt (by omega)).mpr (by omega)
  have h5 : 1 ≤ i.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  exact ⟨s54_rows_ok _ h4 h5, h5, h4, h1, by unfold s54H; omega⟩

/-- Memory owned by node `j` in `s54T`: state words, entries, and allocated bucket arrays. -/
def S54Own (T : Tab) (j a : Nat) : Prop :=
  (Tab.sa j ≤ a ∧ a < Tab.sa j + 32) ∨
  (T.Nd j ∧ ((T.eb j ≤ a ∧ a < T.eb j + 24 * T.room j) ∨
    (T.lb j ≤ a ∧ a < T.lb j + 8 * s54Alloc j) ∨
    (T.ub j ≤ a ∧ a < T.ub j + 8 * s54Alloc j)))

theorem s54T_tip0 (nds : List (List Node)) : (s54T nds).tip0 = 412 := rfl
theorem s54T_R (nds : List (List Node)) : (s54T nds).R = 5 := rfl
theorem s54T_F (nds : List (List Node)) : (s54T nds).F = S54_SP_F := rfl
theorem s54T_tb (nds : List (List Node)) : (s54T nds).tb = KG_SP69 := rfl
theorem s54T_hp (nds : List (List Node)) : (s54T nds).hp = 0x50000 := rfl
theorem s54T_extra (nds : List (List Node)) : (s54T nds).extra = 8 := rfl
theorem s54T_few (nds : List (List Node)) : (s54T nds).few = false := rfl

theorem s54_room_le (nds : List (List Node)) {i : Nat} (hi : (s54T nds).Nd i) :
    (s54T nds).room i ≤ 22528 ∧ 1 ≤ (s54T nds).room i ∧
    (4 ≤ i → (s54T nds).room i ≤ 6144) ∧ 24 * (s54T nds).room i ≤ s54N i.log2 1 := by
  have hi' : 2 ≤ i ∧ i < 824 := hi
  obtain ⟨r, h1, h2, h3, h4⟩ := s54_nodeRow hi'
  simp only [Tab.room, s54T]
  by_cases hlt : i < 412
  · simp only [hlt, ↓reduceIte]
    have hrm := r.room (by omega)
    have c1 := r.cap1; have c2 := r.cap2
    unfold s54Cap
    split_ifs with h206
    · have : 2 ≤ i.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
      have := r.cap4 this
      have hlog7 : i.log2 = 7 := (Nat.log2_eq_iff (by omega)).2 ⟨by omega, by omega⟩
      have h624 : 624 ≤ s54N i.log2 1 := by rw [hlog7]; decide
      omega
    · refine ⟨by omega, by omega, fun h4' => ?_, by omega⟩
      have : 2 ≤ i.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
      exact r.cap4 this
  · simp only [hlt, ↓reduceIte]
    have := r.roomT
    refine ⟨by omega, by omega, fun _ => by omega, by omega⟩

theorem s54_eb_ok (nds : List (List Node)) {i : Nat} (hi : (s54T nds).Nd i) :
    (s54T nds).w i.log2 1 * BitVec.ofNat 64 i + (s54T nds).w i.log2 0 = BitVec.ofNat 64 ((s54T nds).eb i) ∧
    (s54T nds).eb i % 8 = 0 ∧ 0x190000 ≤ (s54T nds).eb i ∧
    (s54T nds).eb i + 24 * (s54T nds).room i ≤ S54_ENT_HI := by
  have hi' : 2 ≤ i ∧ i < 824 := hi
  obtain ⟨r, h1, h2, h3, h4⟩ := s54_nodeRow hi'
  have hr := s54_room_le nds hi
  have s1 := Sr.slot (w := s54N i.log2 1) (show i - 2 ^ i.log2 < s54H i.log2 - 2 ^ i.log2 by omega)
  have e_eq : (s54T nds).eb i = s54E i.log2 + (i - 2 ^ i.log2) * s54N i.log2 1 := rfl
  have e_lo := r.e0; have e_hi := r.e1
  have m1 : (i - 2 ^ i.log2) * s54N i.log2 1 % 8 = 0 := by rw [Nat.mul_mod, r.al1]; simp
  have e_al : (s54T nds).eb i % 8 = 0 := by rw [e_eq]; have := r.al2; omega
  have w_eq : (s54T nds).w i.log2 1 * BitVec.ofNat 64 i + (s54T nds).w i.log2 0 =
      BitVec.ofNat 64 ((s54T nds).eb i) := by
    have w1 : (s54T nds).w i.log2 1 = BitVec.ofNat 64 (s54N i.log2 1) := by
      dsimp only [s54T]; simp only [Nat.reduceEqDiff, and_false, ↓reduceIte]
      unfold s54N; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have w0 : (s54T nds).w i.log2 0 = BitVec.ofNat 64 (s54N i.log2 0) := by
      dsimp only [s54T]; simp only [Nat.reduceEqDiff, and_false, ↓reduceIte]
      unfold s54N; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [w1, w0, e_eq, ← BitVec.ofNat_mul, bv_ofNat_add]
    have hlin := Sr.linW h3 (w := s54N i.log2 1) (v := s54N i.log2 0)
    have hmod : BitVec.ofNat 64 (s54N i.log2 1 * 2 ^ i.log2 + s54N i.log2 0) = BitVec.ofNat 64 (s54E i.log2) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show s54E i.log2 = (s54N i.log2 1 * 2 ^ i.log2 + s54N i.log2 0) % 2 ^ 64 by
        unfold s54E; rw [Nat.mul_comm]]
      simp
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    have := congrArg BitVec.toNat hmod
    simp only [BitVec.toNat_ofNat] at this
    rw [hlin, ← Nat.mod_add_mod, this, Nat.mod_add_mod]
  exact ⟨w_eq, e_al, by omega, by omega⟩

private theorem s54_sh_pow {d : Nat} (hd : 3 ≤ s54N d 5) : 2 ^ s54N d 5 = 8 * 2 ^ (s54N d 5 - 3) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hd
  rw [hk, Nat.add_comm 3 k, pow_add, show 2 ^ 3 = 8 from rfl, Nat.mul_comm]; simp

theorem s54_lb_ok (nds : List (List Node)) {i : Nat} (hi : (s54T nds).Nd i) :
    (BitVec.ofNat 64 i <<< s54Sh i) + (s54T nds).w i.log2 4 = BitVec.ofNat 64 ((s54T nds).lb i) ∧
    (s54T nds).lb i % 8 = 0 ∧ S54_TAB_LO ≤ (s54T nds).lb i ∧
    (s54T nds).lb i + 8 * s54Alloc i ≤ S54_TAB_HI := by
  have hi' : 2 ≤ i ∧ i < 824 := hi
  obtain ⟨r, h1, h2, h3, h4⟩ := s54_nodeRow hi'
  have s2 := Sr.slot (w := 2 ^ s54N i.log2 5) (show i - 2 ^ i.log2 < s54H i.log2 - 2 ^ i.log2 by omega)
  have hsh := s54_sh_pow r.sh_lo
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hw4 : (s54T nds).w i.log2 4 = BitVec.ofNat 64 (s54N i.log2 4) := by
    dsimp only [s54T]; simp only [Nat.reduceEqDiff, and_false, ↓reduceIte]
    unfold s54N; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have ha : (BitVec.ofNat 64 i <<< s54Sh i) + (s54T nds).w i.log2 4 = BitVec.ofNat 64 ((s54T nds).lb i) := by
    rw [hw4]
    have hsw := Sr.shiftW r.sh_hi h3 (v := s54N i.log2 4)
    have hp : (2 ^ i.log2 * 2 ^ s54N i.log2 5 + s54N i.log2 4) % 2 ^ 64 = s54L i.log2 := rfl
    rw [hp] at hsw
    exact hsw
  have hm8 : 2 ^ s54N i.log2 5 % 8 = 0 := by rw [hsh]; omega
  have hal : (s54T nds).lb i % 8 = 0 := by
    change (s54L i.log2 + (i - 2 ^ i.log2) * 2 ^ s54N i.log2 5) % 8 = 0
    have := r.al4
    rw [Nat.add_mod, Nat.mul_mod, hm8]; simp [this]
  have hlo : S54_TAB_LO ≤ (s54T nds).lb i := by
    change S54_TAB_LO ≤ s54L i.log2 + (i - 2 ^ i.log2) * 2 ^ s54N i.log2 5
    have := r.l0; omega
  have hhi : (s54T nds).lb i + 8 * s54Alloc i ≤ S54_TAB_HI := by
    change s54L i.log2 + (i - 2 ^ i.log2) * 2 ^ s54N i.log2 5 + 8 * 2 ^ (s54Sh i - 3) ≤ S54_TAB_HI
    have : 8 * 2 ^ (s54Sh i - 3) = 2 ^ s54N i.log2 5 := hsh.symm
    have := r.lu; have := r.u1; omega
  exact ⟨ha, hal, hlo, hhi⟩

theorem s54_ub_ok (nds : List (List Node)) {i : Nat} (hi : (s54T nds).Nd i) :
    (BitVec.ofNat 64 i <<< s54Sh i) + (s54T nds).w i.log2 7 = BitVec.ofNat 64 ((s54T nds).ub i) ∧
    (s54T nds).ub i % 8 = 0 ∧ S54_TAB_LO ≤ (s54T nds).ub i ∧
    (s54T nds).ub i + 8 * s54Alloc i ≤ S54_TAB_HI := by
  have hi' : 2 ≤ i ∧ i < 824 := hi
  obtain ⟨r, h1, h2, h3, h4⟩ := s54_nodeRow hi'
  have s2 := Sr.slot (w := 2 ^ s54N i.log2 5) (show i - 2 ^ i.log2 < s54H i.log2 - 2 ^ i.log2 by omega)
  have hsh := s54_sh_pow r.sh_lo
  have hw7 : (s54T nds).w i.log2 7 = BitVec.ofNat 64 (s54N i.log2 7) := by
    dsimp only [s54T]; simp only [Nat.reduceEqDiff, and_false, ↓reduceIte]
    unfold s54N; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have ha : (BitVec.ofNat 64 i <<< s54Sh i) + (s54T nds).w i.log2 7 = BitVec.ofNat 64 ((s54T nds).ub i) := by
    rw [hw7]
    have hsw := Sr.shiftW r.sh_hi h3 (v := s54N i.log2 7)
    have hp : (2 ^ i.log2 * 2 ^ s54N i.log2 5 + s54N i.log2 7) % 2 ^ 64 = s54U i.log2 := rfl
    rw [hp] at hsw
    exact hsw
  have hm8 : 2 ^ s54N i.log2 5 % 8 = 0 := by rw [hsh]; omega
  have hal : (s54T nds).ub i % 8 = 0 := by
    change (s54U i.log2 + (i - 2 ^ i.log2) * 2 ^ s54N i.log2 5) % 8 = 0
    have := r.al5
    rw [Nat.add_mod, Nat.mul_mod, hm8]; simp [this]
  have hlo : S54_TAB_LO ≤ (s54T nds).ub i := by
    change S54_TAB_LO ≤ s54U i.log2 + (i - 2 ^ i.log2) * 2 ^ s54N i.log2 5
    have := r.l0; have := r.lu; omega
  have hhi : (s54T nds).ub i + 8 * s54Alloc i ≤ S54_TAB_HI := by
    change s54U i.log2 + (i - 2 ^ i.log2) * 2 ^ s54N i.log2 5 + 8 * 2 ^ (s54Sh i - 3) ≤ S54_TAB_HI
    have : 8 * 2 ^ (s54Sh i - 3) = 2 ^ s54N i.log2 5 := hsh.symm
    have := r.u1; omega
  exact ⟨ha, hal, hlo, hhi⟩

theorem s54_lu_ok (nds : List (List Node)) {i : Nat} (hi : (s54T nds).Nd i) :
    (4 ≤ i → (s54T nds).lb i + 8 * s54Alloc i ≤ (s54T nds).ub i) ∧
    (i < 4 → (s54T nds).ub i = (s54T nds).lb i) := by
  have hi' : 2 ≤ i ∧ i < 824 := hi
  obtain ⟨r, h1, h2, h3, h4⟩ := s54_nodeRow hi'
  have hsh := s54_sh_pow r.sh_lo
  constructor
  · intro h4'
    have hd2 : 2 ≤ i.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
    have ht := r.two hd2
    have hs := Sr.slot (w := 2 ^ s54N i.log2 5) (show i - 2 ^ i.log2 < s54H i.log2 - 2 ^ i.log2 by omega)
    change s54L i.log2 + (i - 2 ^ i.log2) * 2 ^ s54N i.log2 5 + 8 * 2 ^ (s54Sh i - 3) ≤
      s54U i.log2 + (i - 2 ^ i.log2) * 2 ^ s54N i.log2 5
    have : 8 * 2 ^ (s54Sh i - 3) = 2 ^ s54N i.log2 5 := hsh.symm
    omega
  · intro h4'
    have hd1 : i.log2 = 1 := (Nat.log2_eq_iff (by omega)).2 ⟨by omega, by omega⟩
    change s54U i.log2 + (i - 2 ^ i.log2) * 2 ^ s54N i.log2 5 =
      s54L i.log2 + (i - 2 ^ i.log2) * 2 ^ s54N i.log2 5
    rw [r.one hd1]

private theorem s54_xor_one_aux : ∀ i < 824, 2 ≤ i → (i ^^^ 1).log2 = i.log2 ∧ (i < 206 ↔ i ^^^ 1 < 206) := by
  decide +kernel

theorem s54_mod_ok (nds : List (List Node)) {i : Nat} (hi : (s54T nds).Nd i) :
    1 ≤ s54Mod i ∧ s54Mod i ≤ s54Alloc i ∧ s54Mod (i ^^^ 1) = s54Mod i ∧ s54Mod i ≤ 2 ^ 20 ∧
    (i < 206 → (s54T nds).w i.log2 3 = BitVec.ofNat 64 (s54Mod i + (if s54Mod i = 36 then 16 * 2 ^ 32 else 0))) := by
  have hi' : 2 ≤ i ∧ i < 824 := hi
  obtain ⟨r, h1, h2, h3, h4⟩ := s54_nodeRow hi'
  have ⟨hlog, hxor⟩ := s54_xor_one_aux i hi'.2 hi'.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold s54Mod; split_ifs; exact r.mod1; exact le_rfl
  · unfold s54Mod s54Alloc s54Sh
    split_ifs
    · exact r.mod_alloc
    · exact Nat.one_le_two_pow
  · unfold s54Mod; rw [hlog]; by_cases h : i < 206 <;> simp [h, show (i ^^^ 1 < 206) ↔ (i < 206) from hxor.symm]
  · unfold s54Mod; split_ifs; exact r.mod_20; decide
  · intro hlt
    have hd8 : i.log2 < 8 := (Nat.log2_lt (by omega)).mpr (by omega)
    have hw3 := r.w3_eq hd8
    unfold s54Mod; rw [if_pos hlt]
    dsimp only [s54T]; simp only [Nat.reduceEqDiff, and_false, ↓reduceIte]
    have : s54W i.log2 3 = BitVec.ofNat 64 (s54N i.log2 3) := by
      unfold s54N; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [this, hw3]

theorem s54Own_range (nds : List (List Node)) {j a : Nat} (hj : j < 824) (h : S54Own (s54T nds) j a) :
    0x110000 ≤ a ∧ a < S54_TAB_HI := by
  rcases h with h | ⟨nd, h1 | h1 | h1⟩
  · simp only [Tab.sa, S54_TAB_HI] at h ⊢; omega
  · have := s54_eb_ok nds nd; simp only [S54_ENT_HI, S54_TAB_HI] at *; omega
  · have := s54_lb_ok nds nd; simp only [S54_TAB_LO, S54_TAB_HI] at *; omega
  · have := s54_ub_ok nds nd; simp only [S54_TAB_LO, S54_TAB_HI] at *; omega

theorem s54Own_scr (nds : List (List Node)) {j a : Nat} (hj : j < 824) (h : S54Own (s54T nds) j a) :
    ¬ Scr (s54T nds) a ∧ a < MEMORY_BYTES := by
  have h1 := s54Own_range nds hj h
  simp only [Scr, s54T, S54_SP_F, KG_SP69, MEMORY_BYTES, S54_TAB_HI] at h1 ⊢
  omega

private theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · exact (Nat.le_log2 (by omega)).mpr (((Nat.le_log2 (by omega)).mp le_rfl).trans h)

theorem s54T_sep (nds : List (List Node)) :
    ∀ i j a, 1 ≤ i → i < 824 → 1 ≤ j → j < 824 → S54Own (s54T nds) i a → S54Own (s54T nds) j a → i = j := by
  suffices key : ∀ i j a, 1 ≤ i → i < 824 → 1 ≤ j → j < 824 → i < j →
      S54Own (s54T nds) i a → S54Own (s54T nds) j a → False by
    intro i j a h1 h2 h3 h4 ha hb
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact False.elim (key i j a h1 h2 h3 h4 hlt ha hb)
    · exact heq
    · exact False.elim (key j i a h3 h4 h1 h2 hgt hb ha)
  intro i j a hi1 hi2 hj1 hj2 hij ha hb
  rcases ha with h1 | ⟨ni, h1 | h1 | h1⟩ <;> rcases hb with h2 | ⟨nj, h2 | h2 | h2⟩
  · simp only [Tab.sa] at h1 h2; omega
  · simp only [Tab.sa] at h1; have := s54_eb_ok nds nj; omega
  · simp only [Tab.sa] at h1; have := s54_lb_ok nds nj; simp only [S54_TAB_LO] at *; omega
  · simp only [Tab.sa] at h1; have := s54_ub_ok nds nj; simp only [S54_TAB_LO] at *; omega
  · simp only [Tab.sa] at h2; have := s54_eb_ok nds ni; omega
  · -- eb vs eb
    have ei := s54_eb_ok nds ni; have ej := s54_eb_ok nds nj
    have rm := (s54_room_le nds ni).2.2.2
    obtain ⟨ri, _, hi9, hi3, hi4⟩ := s54_nodeRow ni
    obtain ⟨rj, _, hj9, hj3, hj4⟩ := s54_nodeRow nj
    have hlog : i.log2 ≤ j.log2 := nat_log2_mono hij.le
    rcases lt_or_eq_of_le hlog with hlt | heq
    · have ha' := (s54_rows_apart j.log2 hj9 i.log2 hi9 (by omega) hlt hj9).1
      have sl := Sr.slot (w := s54N i.log2 1) (show i - 2 ^ i.log2 < s54H i.log2 - 2 ^ i.log2 by omega)
      change s54E i.log2 + (i - 2 ^ i.log2) * s54N i.log2 1 ≤ a ∧ a < s54E i.log2 + (i - 2 ^ i.log2) * s54N i.log2 1 + 24 * (s54T nds).room i at h1
      change s54E j.log2 + (j - 2 ^ j.log2) * s54N j.log2 1 ≤ a ∧ _ at h2
      omega
    · have : i + 1 ≤ j := hij
      have sl : (i - 2 ^ i.log2) * s54N i.log2 1 + s54N i.log2 1 ≤ (j - 2 ^ i.log2) * s54N i.log2 1 := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      change s54E i.log2 + (i - 2 ^ i.log2) * s54N i.log2 1 ≤ a ∧ a < s54E i.log2 + (i - 2 ^ i.log2) * s54N i.log2 1 + 24 * (s54T nds).room i at h1
      change s54E j.log2 + (j - 2 ^ j.log2) * s54N j.log2 1 ≤ a ∧ _ at h2
      rw [← heq] at h2
      omega
  · have := s54_eb_ok nds ni; have := s54_lb_ok nds nj; simp only [S54_ENT_HI, S54_TAB_LO] at *; omega
  · have := s54_eb_ok nds ni; have := s54_ub_ok nds nj; simp only [S54_ENT_HI, S54_TAB_LO] at *; omega
  · simp only [Tab.sa] at h2; have := s54_lb_ok nds ni; simp only [S54_TAB_LO] at *; omega
  · have := s54_lb_ok nds ni; have := s54_eb_ok nds nj; simp only [S54_ENT_HI, S54_TAB_LO] at *; omega
  · -- lb vs lb
    obtain ⟨ri, _, hi9, hi3, hi4⟩ := s54_nodeRow ni
    obtain ⟨rj, _, hj9, hj3, hj4⟩ := s54_nodeRow nj
    have hlog : i.log2 ≤ j.log2 := nat_log2_mono hij.le
    have hshi := s54_sh_pow ri.sh_lo
    have hshj := s54_sh_pow rj.sh_lo
    rcases lt_or_eq_of_le hlog with hlt | heq
    · have ha' := (s54_rows_apart j.log2 hj9 i.log2 hi9 (by omega) hlt hj9).2
      have hlu := ri.lu
      have sl := Sr.slot (w := 2 ^ s54N i.log2 5) (show i - 2 ^ i.log2 < s54H i.log2 - 2 ^ i.log2 by omega)
      change s54L i.log2 + (i - 2 ^ i.log2) * 2 ^ s54N i.log2 5 ≤ a ∧ a < s54L i.log2 + (i - 2 ^ i.log2) * 2 ^ s54N i.log2 5 + 8 * 2 ^ (s54Sh i - 3) at h1
      change s54L j.log2 + (j - 2 ^ j.log2) * 2 ^ s54N j.log2 5 ≤ a ∧ _ at h2
      have : 8 * 2 ^ (s54Sh i - 3) = 2 ^ s54N i.log2 5 := hshi.symm
      omega
    · have sl : (i - 2 ^ i.log2) * 2 ^ s54N i.log2 5 + 2 ^ s54N i.log2 5 ≤ (j - 2 ^ i.log2) * 2 ^ s54N i.log2 5 := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      change s54L i.log2 + (i - 2 ^ i.log2) * 2 ^ s54N i.log2 5 ≤ a ∧ a < s54L i.log2 + (i - 2 ^ i.log2) * 2 ^ s54N i.log2 5 + 8 * 2 ^ (s54Sh i - 3) at h1
      change s54L j.log2 + (j - 2 ^ j.log2) * 2 ^ s54N j.log2 5 ≤ a ∧ _ at h2
      have : 8 * 2 ^ (s54Sh i - 3) = 2 ^ s54N i.log2 5 := hshi.symm
      rw [← heq] at h2
      omega
  · -- lb vs ub
    obtain ⟨ri, _, hi9, hi3, hi4⟩ := s54_nodeRow ni
    obtain ⟨rj, _, hj9, hj3, hj4⟩ := s54_nodeRow nj
    have hlog : i.log2 ≤ j.log2 := nat_log2_mono hij.le
    have hshi := s54_sh_pow ri.sh_lo
    rcases lt_or_eq_of_le hlog with hlt | heq
    · have ha' := (s54_rows_apart j.log2 hj9 i.log2 hi9 (by omega) hlt hj9).2
      have hlu := ri.lu
      have hlu2 := rj.lu
      have sl := Sr.slot (w := 2 ^ s54N i.log2 5) (show i - 2 ^ i.log2 < s54H i.log2 - 2 ^ i.log2 by omega)
      change s54L i.log2 + (i - 2 ^ i.log2) * 2 ^ s54N i.log2 5 ≤ a ∧ a < s54L i.log2 + (i - 2 ^ i.log2) * 2 ^ s54N i.log2 5 + 8 * 2 ^ (s54Sh i - 3) at h1
      change s54U j.log2 + (j - 2 ^ j.log2) * 2 ^ s54N j.log2 5 ≤ a ∧ _ at h2
      have : 8 * 2 ^ (s54Sh i - 3) = 2 ^ s54N i.log2 5 := hshi.symm
      omega
    · by_cases hd1 : i.log2 = 1
      · have : i = 2 ∧ j = 3 := by
          have : 2 ≤ i ∧ i < 4 := ⟨ni.1, (Nat.log2_lt (by omega)).mp (by omega : i.log2 < 2)⟩
          have : 2 ≤ j ∧ j < 4 := ⟨nj.1, (Nat.log2_lt (by omega)).mp (by omega : j.log2 < 2)⟩
          omega
        rcases this with ⟨rfl, rfl⟩
        change s54L 1 + 0 * 2 ^ s54N 1 5 ≤ a ∧ a < s54L 1 + 0 * 2 ^ s54N 1 5 + 8 * 2 ^ (s54Sh 2 - 3) at h1
        change s54U 1 + 1 * 2 ^ s54N 1 5 ≤ a ∧ _ at h2
        have hri1 := ri.one (by decide)
        change s54U 1 = s54L 1 at hri1
        rw [hri1] at h2
        have : 8 * 2 ^ (s54Sh 2 - 3) = 2 ^ s54N 1 5 := hshi.symm
        omega
      · have hd2 : 2 ≤ i.log2 := by omega
        have hlu := ri.two hd2
        have sl := Sr.slot (w := 2 ^ s54N i.log2 5) (show i - 2 ^ i.log2 < s54H i.log2 - 2 ^ i.log2 by omega)
        change s54L i.log2 + (i - 2 ^ i.log2) * 2 ^ s54N i.log2 5 ≤ a ∧ a < s54L i.log2 + (i - 2 ^ i.log2) * 2 ^ s54N i.log2 5 + 8 * 2 ^ (s54Sh i - 3) at h1
        change s54U j.log2 + (j - 2 ^ j.log2) * 2 ^ s54N j.log2 5 ≤ a ∧ _ at h2
        have : 8 * 2 ^ (s54Sh i - 3) = 2 ^ s54N i.log2 5 := hshi.symm
        rw [← heq] at h2
        omega
  · simp only [Tab.sa] at h2; have := s54_ub_ok nds ni; simp only [S54_TAB_LO] at *; omega
  · have := s54_ub_ok nds ni; have := s54_eb_ok nds nj; simp only [S54_ENT_HI, S54_TAB_LO] at *; omega
  · -- ub vs lb
    obtain ⟨ri, _, hi9, hi3, hi4⟩ := s54_nodeRow ni
    obtain ⟨rj, _, hj9, hj3, hj4⟩ := s54_nodeRow nj
    have hlog : i.log2 ≤ j.log2 := nat_log2_mono hij.le
    have hshi := s54_sh_pow ri.sh_lo
    rcases lt_or_eq_of_le hlog with hlt | heq
    · have ha' := (s54_rows_apart j.log2 hj9 i.log2 hi9 (by omega) hlt hj9).2
      have sl := Sr.slot (w := 2 ^ s54N i.log2 5) (show i - 2 ^ i.log2 < s54H i.log2 - 2 ^ i.log2 by omega)
      change s54U i.log2 + (i - 2 ^ i.log2) * 2 ^ s54N i.log2 5 ≤ a ∧ a < s54U i.log2 + (i - 2 ^ i.log2) * 2 ^ s54N i.log2 5 + 8 * 2 ^ (s54Sh i - 3) at h1
      change s54L j.log2 + (j - 2 ^ j.log2) * 2 ^ s54N j.log2 5 ≤ a ∧ _ at h2
      have : 8 * 2 ^ (s54Sh i - 3) = 2 ^ s54N i.log2 5 := hshi.symm
      omega
    · by_cases hd1 : i.log2 = 1
      · have : i = 2 ∧ j = 3 := by
          have : 2 ≤ i ∧ i < 4 := ⟨ni.1, (Nat.log2_lt (by omega)).mp (by omega : i.log2 < 2)⟩
          have : 2 ≤ j ∧ j < 4 := ⟨nj.1, (Nat.log2_lt (by omega)).mp (by omega : j.log2 < 2)⟩
          omega
        rcases this with ⟨rfl, rfl⟩
        change s54U 1 + 0 * 2 ^ s54N 1 5 ≤ a ∧ a < s54U 1 + 0 * 2 ^ s54N 1 5 + 8 * 2 ^ (s54Sh 2 - 3) at h1
        change s54L 1 + 1 * 2 ^ s54N 1 5 ≤ a ∧ _ at h2
        have hri1 := ri.one (by decide)
        change s54U 1 = s54L 1 at hri1
        rw [hri1] at h1
        have : 8 * 2 ^ (s54Sh 2 - 3) = 2 ^ s54N 1 5 := hshi.symm
        omega
      · have hd2 : 2 ≤ i.log2 := by omega
        have hlu := ri.two hd2
        have sl := Sr.slot (w := 2 ^ s54N i.log2 5) (show j - 2 ^ i.log2 < s54H i.log2 - 2 ^ i.log2 by rw [heq]; omega)
        have hshj : s54Sh j = s54N i.log2 5 := by unfold s54Sh; rw [← heq]
        change s54U i.log2 + (i - 2 ^ i.log2) * 2 ^ s54N i.log2 5 ≤ a ∧ a < s54U i.log2 + (i - 2 ^ i.log2) * 2 ^ s54N i.log2 5 + 8 * 2 ^ (s54Sh i - 3) at h1
        change s54L j.log2 + (j - 2 ^ j.log2) * 2 ^ s54N j.log2 5 ≤ a ∧ a < s54L j.log2 + (j - 2 ^ j.log2) * 2 ^ s54N j.log2 5 + 8 * 2 ^ (s54Sh j - 3) at h2
        have : 8 * 2 ^ (s54Sh i - 3) = 2 ^ s54N i.log2 5 := hshi.symm
        rw [← heq, hshj] at h2
        omega
  · -- ub vs ub
    obtain ⟨ri, _, hi9, hi3, hi4⟩ := s54_nodeRow ni
    obtain ⟨rj, _, hj9, hj3, hj4⟩ := s54_nodeRow nj
    have hlog : i.log2 ≤ j.log2 := nat_log2_mono hij.le
    have hshi := s54_sh_pow ri.sh_lo
    rcases lt_or_eq_of_le hlog with hlt | heq
    · have ha' := (s54_rows_apart j.log2 hj9 i.log2 hi9 (by omega) hlt hj9).2
      have hlu := rj.lu
      have sl := Sr.slot (w := 2 ^ s54N i.log2 5) (show i - 2 ^ i.log2 < s54H i.log2 - 2 ^ i.log2 by omega)
      change s54U i.log2 + (i - 2 ^ i.log2) * 2 ^ s54N i.log2 5 ≤ a ∧ a < s54U i.log2 + (i - 2 ^ i.log2) * 2 ^ s54N i.log2 5 + 8 * 2 ^ (s54Sh i - 3) at h1
      change s54U j.log2 + (j - 2 ^ j.log2) * 2 ^ s54N j.log2 5 ≤ a ∧ _ at h2
      have : 8 * 2 ^ (s54Sh i - 3) = 2 ^ s54N i.log2 5 := hshi.symm
      omega
    · have sl : (i - 2 ^ i.log2) * 2 ^ s54N i.log2 5 + 2 ^ s54N i.log2 5 ≤ (j - 2 ^ i.log2) * 2 ^ s54N i.log2 5 := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      change s54U i.log2 + (i - 2 ^ i.log2) * 2 ^ s54N i.log2 5 ≤ a ∧ a < s54U i.log2 + (i - 2 ^ i.log2) * 2 ^ s54N i.log2 5 + 8 * 2 ^ (s54Sh i - 3) at h1
      change s54U j.log2 + (j - 2 ^ j.log2) * 2 ^ s54N j.log2 5 ≤ a ∧ _ at h2
      have : 8 * 2 ^ (s54Sh i - 3) = 2 ^ s54N i.log2 5 := hshi.symm
      rw [← heq] at h2
      omega

/-! ### 2. `Fits` Transport from `Sr.TopE.searchTab` to `s54T` -/

private theorem s54_cap_eq :
    ∀ i < 412, 2 ≤ i → s54Cap i = (Sr.TopE.searchTab 3 S54_SP_F KG_SP69 0x50000 0#64 {}).cap i := by
  decide +kernel

private theorem s54_bt_eq :
    ∀ i < 412, 1 ≤ i → s54Mod (2 * i) = (Sr.TopE.searchTab 3 S54_SP_F KG_SP69 0x50000 0#64 {}).bt (2 * i) := by
  decide +kernel

private theorem s54_w6_eq :
    ∀ d < 10,
      (if d = 9 ∧ (6 : Nat) = 6 then msWords.getD (msOffset 3 + (8 * 9 + 6)) 0 else s54W d 6) =
        msWords.getD (msOffset 3 + (8 * d + 6)) 0 := by
  decide +kernel

private theorem fits_congr {T1 T2 : Tab} {c : Ctx}
    (htip : T2.tip0 = T1.tip0) (hfew : T2.few = T1.few)
    (hR : T2.R = T1.R) (hx2 : T2.x2 = T1.x2) (hin : T2.inputs = T1.inputs)
    (hcap : ∀ i, 2 ≤ i → i < T1.tip0 → T2.cap i = T1.cap i)
    (hbt : ∀ i, 1 ≤ i → i < T1.tip0 → T2.bt (2 * i) = T1.bt (2 * i))
    (hw : ∀ d < 10, T2.w d 6 = T1.w d 6) (htip_le : T1.tip0 ≤ 512) :
    ∀ (t : Tr) (i k x : Nat), i < 2 * T1.tip0 → Fits T1 c t i k x → Fits T2 c t i k x
  | .tip r, i, k, x, hi2, h => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have hlog : i.log2 < 10 := (Nat.log2_lt (by omega)).mpr (by omega)
    refine ⟨by rw [htip]; exact h1, by rw [htip]; exact h2, by rw [hR]; exact h3,
      by dsimp [Tab.inp] at *; rw [hin]; exact h4, fun n hn => ?_⟩
    rw [hR] at hn
    obtain ⟨hfew', l, tree, x', lf, hl, hn', hx, htx, hw', hlf, hlt, hlen, hq⟩ := h5 n hn
    refine ⟨by rw [hfew]; exact hfew', l, tree, x', lf, hl, hn', hx,
      by rw [hx2]; exact htx, by rw [hw _ hlog]; exact hw',
      by rw [htip]; exact hlf, by rw [htip]; exact hlt,
      by rw [hin]; exact hlen, by rw [hin]; exact hq⟩
  | .join b n l r, i, k, x, hi2, h => by
    obtain ⟨h1, h2, h3, h4, h5, hl, hr⟩ := h
    have hlog : i.log2 < 10 := (Nat.log2_lt (by omega)).mpr (by omega)
    refine ⟨h1, by rw [htip]; exact h2, fun hne => ?_, ?_, h5,
      fits_congr htip hfew hR hx2 hin hcap hbt hw htip_le l (2 * i) (k - 1) (2 * x) (by omega) hl,
      fits_congr htip hfew hR hx2 hin hcap hbt hw htip_le r (2 * i + 1) (k - 1) (2 * x + 1) (by omega) hr⟩
    · obtain ⟨hc, ha⟩ := h3 hne
      refine ⟨by rw [hcap i (by omega) h2]; exact hc, ?_⟩
      dsimp only [Tab.hdJ] at ha ⊢
      rw [hw _ hlog, hx2]
      exact ha
    · rw [hbt i h1 h2]; exact h4

theorem s54T_fits (nds : List (List Node)) (hsz : ∀ lf < 412, (nds.getD lf []).length = 3) :
    Fits (s54T nds) (htCtx 3 0 nds) (htShape 3) 1 (htHeight 3) 0 :=
  fits_congr (T1 := Sr.TopE.searchTab 3 S54_SP_F KG_SP69 0x50000 0#64 (Sr.TopE.htInputs nds))
    (T2 := s54T nds)
    rfl rfl rfl rfl rfl
    (fun i h2 hlt => s54_cap_eq i hlt h2)
    (fun i h1 hlt => s54_bt_eq i hlt h1)
    s54_w6_eq (by change 412 ≤ 512; decide)
    (htShape 3) 1 (htHeight 3) 0 (by change 1 < 2 * 412; decide)
    (Sr.TopE.ht_fits (l := 3) (F := S54_SP_F) (tb := KG_SP69) (hp := 0x50000) (tree := 0) (by decide) hsz)

/-! ### 3. Modular Bucket & Node Predicates for `S54Kg` -/

/-- Exact modular bucket invariant (`m` buckets `[0..m)` via `inResidue m`). -/
def S54Bkts (f : Nat) (s : MachineState) (a eb m : Nat) (es : List PEnt) (L : List Nat) : Prop :=
  ∀ x < m, Bkt f s (a + 8 * x) eb (inResidue m es L x)

theorem S54Bkts.congr {f : Nat} {s t : MachineState} {a eb m n : Nat} {es : List PEnt} {L : List Nat}
    (h : Eqr s t eb (eb + 24 * n)) (h' : Eqr s t a (a + 8 * m)) (hL : ∀ k ∈ L, k < n)
    (hB : S54Bkts f s a eb m es L) : S54Bkts f t a eb m es L := fun x hx =>
  ⟨(h' _ (by omega) (by omega)).trans (hB x hx).1,
   (hB x hx).2.congr fun k hk => fld_congr h (hL k (List.mem_filter.mp hk).1)⟩

theorem S54Bkts.frameZ {s t : MachineState} {f a eb m n : Nat} {es : List PEnt} {L : List Nat}
    (he : ∀ j < n, t.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)))
    (hb : ∀ x < m, t.getMem (BitVec.ofNat 64 (a + 8 * x)) = s.getMem (BitVec.ofNat 64 (a + 8 * x)))
    (hL : ∀ j ∈ L, j < n) (hB : S54Bkts f s a eb m es L) : S54Bkts f t a eb m es L := fun x hx =>
  ⟨(hb x hx).trans (hB x hx).1,
   Chain.frameZ he _ (fun j hj => hL j (List.mem_of_mem_filter hj)) (hB x hx).2⟩

structure S54NodeL (T : Tab) (s : MachineState) (i rd : Nat) (es : List PEnt) : Prop where
  cnt : s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 es.length
  room : es.length ≤ T.room i
  le : rd ≤ es.length
  ents : EntsAt s (T.eb i) es
  nx : ∀ j < es.length, rd ≤ j → fld 32 s (T.eb i) j = 0
  us : ∀ j < es.length, fld 48 s (T.eb i) j = 0 ∨ fld 48 s (T.eb i) j = 1 ∧ Twin es j
  bk : S54Bkts 32 s (T.lb i) (T.eb i) (T.bt i) es (List.range rd)

def S54LazyAt (T : Tab) (s : MachineState) : Tr → Nat → Nat → PSt → Prop
  | .tip r, i, rd, .tip es => S54NodeL T s i rd es ∧ es.length ≤ r ∧ ∀ e ∈ es, e.li = 0 ∧ e.ri = 0
  | .join _ _ tl tr, i, rd, .join es l r st q => (i ≠ 1 → S54NodeL T s i rd es) ∧
      s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st ∧ WaitAt T s i st q ∧
      (∀ e ∈ es, e.li < l.es.length ∧ e.ri < r.es.length) ∧ (∀ p ∈ q, p.1 < l.es.length ∧ p.2 < r.es.length) ∧
      S54LazyAt T s tl (2 * i) (min ((st + 1) / 2) l.es.length) l ∧
      S54LazyAt T s tr (2 * i + 1) (min (st / 2) r.es.length) r
  | _, _, _, _ => False

def S54UseB (T : Tab) (s : MachineState) (i : Nat) (es : List PEnt) (us : List Nat) : Prop :=
  if i % 2 = 0 then Bkt 48 s (T.ub i) (T.eb i) us
  else S54Bkts 48 s (T.ub i) (T.eb i) (T.bt i) es us

structure S54NodeD (T : Tab) (s : MachineState) (i rd : Nat) (es : List PEnt) (nF : Nat) (us : List Nat) : Prop where
  cnt : s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 es.length
  full : s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 nF
  room : es.length ≤ T.room i
  rdl : rd ≤ nF
  le : nF ≤ es.length
  ents : EntsAt s (T.eb i) es
  lt : ∀ j ∈ us, j < es.length
  nodup : us.Nodup
  use : S54UseB T s i es us
  nx : 4 ≤ i → ∀ j < es.length, rd ≤ j → fld 32 s (T.eb i) j = 0
  bk : 4 ≤ i → S54Bkts 32 s (T.lb i) (T.eb i) (T.bt i) es (List.range rd)

structure S54NodeK (T : Tab) (s : MachineState) (i rd : Nat) (es : List PEnt) : Prop where
  cnt : s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 es.length
  room : es.length ≤ T.room i
  le : rd ≤ es.length
  ents : EntsAt s (T.eb i) es
  nx : ∀ j < es.length, rd ≤ j → fld 32 s (T.eb i) j = 0
  bk : S54Bkts 32 s (T.lb i) (T.eb i) (T.bt i) es (List.range rd)

def S54Same (T : Tab) (A : Nat → Prop) (s t : MachineState) : Prop :=
  ∀ a < MEMORY_BYTES, ¬ Scr T a → ¬ A a → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)

def S54Keep (T : Tab) (s t : MachineState) : Prop :=
  RegsPreserved allClob s t ∧
  MemEqOutside [(0x1000, 0x1060), (0x110000, S54_TAB_HI), (T.F + 112, T.F + 144)] s t

def S54SubO (T : Tab) (i a : Nat) : Prop := ∃ j, Sub i j ∧ j < 2 * T.tip0 ∧ S54Own T j a

abbrev S54Wr (T : Tab) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x70000, 0x84c00), (0x110000, S54_TAB_HI), (T.F + 112, T.F + 144)]

def S54Chg (T : Tab) (S : Nat → Prop) (s t : MachineState) : Prop :=
  ∀ a < MEMORY_BYTES, ¬ Scr T a →
    (∀ j, 1 ≤ j → j < 2 * T.tip0 → S j → ¬ S54Own T j a) →
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)

def S54ChgB (T : Tab) (S : Nat → Prop) (s t : MachineState) : Prop :=
  ∀ a < MEMORY_BYTES, ¬ Scr T a →
    ¬ (0x118000 ≤ a ∧ a < 0x190000 ∨ 0x58c000 ≤ a ∧ a < 0x5b8000) →
    (∀ j, 1 ≤ j → j < 2 * T.tip0 → S j → ¬ S54Own T j a) →
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)

def S54ZW (T : Tab) (i : Nat) : Nat := if i % 2 = 0 then 1 else T.bt i

/-! ### 4. Frame, `Same`, and Tree Structural Lemmas -/

theorem S54Same.trans {T : Tab} {A : Nat → Prop} {s t u : MachineState}
    (h : S54Same T A s t) (h' : S54Same T A t u) : S54Same T A s u :=
  fun a ha h1 h2 => (h' a ha h1 h2).trans (h a ha h1 h2)

theorem S54Same.mono {T : Tab} {A B : Nat → Prop} {s t : MachineState}
    (h : S54Same T A s t) (hA : ∀ a, A a → B a) : S54Same T B s t :=
  fun a ha h1 h2 => h a ha h1 fun h3 => h2 (hA a h3)

theorem S54Same.of_eq {T : Tab} {A : Nat → Prop} {s t : MachineState}
    (h : ∀ a, t.getMem a = s.getMem a) : S54Same T A s t :=
  fun _ _ _ _ => h _

theorem S54Same.own {nds : List (List Node)} {A : Nat → Prop} {s t : MachineState}
    (h : S54Same (s54T nds) A s t) {j : Nat} (hj : j < 824) {a : Nat}
    (ho : S54Own (s54T nds) j a) (hA : ¬ A a) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) :=
  h a (s54Own_scr nds hj ho).2 (s54Own_scr nds hj ho).1 hA

theorem S54Keep.trans {T : Tab} {s t u : MachineState} (h : S54Keep T s t) (h' : S54Keep T t u) :
    S54Keep T s u :=
  ⟨h.1.trans h'.1 (fun _ x => x) (fun _ x => x), fun a ha => (h'.2 a ha).trans (h.2 a ha)⟩

theorem S54Keep.of_eq {T : Tab} {s t : MachineState} (h : RegsPreserved allClob s t)
    (h' : ∀ a, t.getMem a = s.getMem a) : S54Keep T s t :=
  ⟨h, fun a _ => h' a⟩

theorem S54SubO.not {nds : List (List Node)} {i j a : Nat} (hi : 1 ≤ i) (hj : 1 ≤ j) (hj' : j < 824)
    (ho : S54Own (s54T nds) j a) (h : ¬ Sub i j) : ¬ S54SubO (s54T nds) i a :=
  fun ⟨k, h1, h2, h3⟩ => h (s54T_sep nds k j a (hi.trans h1.geZ) h2 hj hj' h3 ho ▸ h1)

theorem S54NodeL.frameZ {nds : List (List Node)} {s t : MachineState} {i rd : Nat} {es : List PEnt}
    (hi : (s54T nds).Nd i) (hm : ∀ a, S54Own (s54T nds) i a → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a))
    (h : S54NodeL (s54T nds) s i rd es) : S54NodeL (s54T nds) t i rd es := by
  have hr := h.room
  have hhi : i < 824 := hi.2
  have he : ∀ j < es.length, ∀ z < 24,
      t.getMem (BitVec.ofNat 64 ((s54T nds).eb i + 24 * j + z)) =
      s.getMem (BitVec.ofNat 64 ((s54T nds).eb i + 24 * j + z)) := fun j hj z hz =>
    hm _ (Or.inr ⟨hi, Or.inl ⟨by omega, by omega⟩⟩)
  have hl : ∀ j < es.length, Sr.lw t ((s54T nds).eb i) j = Sr.lw s ((s54T nds).eb i) j :=
    fun j hj => by unfold Sr.lw; rw [he j hj 16 (by omega)]
  have hf : ∀ f, ∀ j < es.length, Sr.fld f t ((s54T nds).eb i) j = Sr.fld f s ((s54T nds).eb i) j :=
    fun f j hj => by unfold Sr.fld; rw [hl j hj]
  have hm_le := (s54_mod_ok nds hi).2.1
  refine ⟨(hm _ (Or.inl ⟨le_rfl, by omega⟩)).trans h.cnt, hr, h.le, fun j hj => ?_,
    fun j hj h' => (hf _ j hj).trans (h.nx j hj h'), fun j hj => ?_, ?_⟩
  · obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h.ents j hj
    exact ⟨⟨(he j hj 0 (by omega)).trans h1, (he j hj 8 (by omega)).trans h2, h3⟩, by rw [hl j hj]; exact h4, h5⟩
  · rw [hf _ j hj]; exact h.us j hj
  · refine S54Bkts.frameZ (fun j hj => he j hj 16 (by omega)) (fun x hx => ?_)
      (fun j hj => (List.mem_range.mp hj).trans_le h.le) h.bk
    exact hm _ (Or.inr ⟨hi, Or.inr (.inl ⟨by omega, by change _ < _ + 8 * s54Alloc i; have : x < s54Alloc i := Nat.lt_of_lt_of_le hx hm_le; omega⟩)⟩)

theorem S54NodeL.frameW {nds : List (List Node)} {s t : MachineState} {i rd : Nat} {es : List PEnt}
    (hi : (s54T nds).Nd i)
    (hm : ∀ a, S54Own (s54T nds) i a → ¬ (Tab.sa i + 8 ≤ a ∧ a < Tab.sa i + 32) →
      t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a))
    (h : S54NodeL (s54T nds) s i rd es) : S54NodeL (s54T nds) t i rd es := by
  have hr := h.room
  have hhi : i < 824 := hi.2
  have he : ∀ j < es.length, ∀ z < 24,
      t.getMem (BitVec.ofNat 64 ((s54T nds).eb i + 24 * j + z)) =
      s.getMem (BitVec.ofNat 64 ((s54T nds).eb i + 24 * j + z)) := fun j hj z hz =>
    hm _ (Or.inr ⟨hi, Or.inl ⟨by omega, by omega⟩⟩) (by have := s54_eb_ok nds hi; simp only [Tab.sa, S54_ENT_HI] at *; omega)
  have hl : ∀ j < es.length, Sr.lw t ((s54T nds).eb i) j = Sr.lw s ((s54T nds).eb i) j :=
    fun j hj => by unfold Sr.lw; rw [he j hj 16 (by omega)]
  have hf : ∀ f, ∀ j < es.length, Sr.fld f t ((s54T nds).eb i) j = Sr.fld f s ((s54T nds).eb i) j :=
    fun f j hj => by unfold Sr.fld; rw [hl j hj]
  have hm_le := (s54_mod_ok nds hi).2.1
  refine ⟨(hm _ (Or.inl ⟨le_rfl, by omega⟩) (by omega)).trans h.cnt, hr, h.le, fun j hj => ?_,
    fun j hj h' => (hf _ j hj).trans (h.nx j hj h'), fun j hj => ?_, ?_⟩
  · obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h.ents j hj
    exact ⟨⟨(he j hj 0 (by omega)).trans h1, (he j hj 8 (by omega)).trans h2, h3⟩, by rw [hl j hj]; exact h4, h5⟩
  · rw [hf _ j hj]; exact h.us j hj
  · refine S54Bkts.frameZ (fun j hj => he j hj 16 (by omega)) (fun x hx => ?_)
      (fun j hj => (List.mem_range.mp hj).trans_le h.le) h.bk
    exact hm _ (Or.inr ⟨hi, Or.inr (.inl ⟨by omega, by change _ < _ + 8 * s54Alloc i; have : x < s54Alloc i := Nat.lt_of_lt_of_le hx hm_le; omega⟩)⟩)
      (by have := s54_lb_ok nds hi; simp only [Tab.sa, S54_TAB_LO] at *; omega)

theorem S54LazyAt.nodeZ {T : Tab} {s : MachineState} {t : Tr} {i rd : Nat} {st : PSt}
    (h : S54LazyAt T s t i rd st) (hi : i ≠ 1) : S54NodeL T s i rd st.es := by
  cases t <;> cases st <;> first | exact h.elim | exact h.1 | exact h.1 hi

theorem S54LazyAt.frameZ {nds : List (List Node)} {c : Ctx} {s u : MachineState} :
    ∀ {t : Tr} {i rd k x : Nat} {st : PSt}, Fits (s54T nds) c t i k x → 1 ≤ i →
      (∀ j, Sub i j → j < 824 → ∀ a, S54Own (s54T nds) j a →
        u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) →
      S54LazyAt (s54T nds) s t i rd st → S54LazyAt (s54T nds) u t i rd st
  | .tip r, i, rd, k, x, .tip es, hF, _, hm, ⟨h1, h2, h3⟩ => by
    have := hF.1; have := hF.2.1
    exact ⟨h1.frameZ ⟨by change 412 ≤ i at *; omega, hF.2.1⟩ (hm i (Sub.reflZ i) hF.2.1), h2, h3⟩
  | .join b n tl tr, i, rd, k, x, .join es l r st q, hF, hi, hm, ⟨h1, h2, h3, h4, h5, h6, h7⟩ => by
    obtain ⟨_, f2, _, _, _, f6, f7⟩ := hF
    change i < 412 at f2
    have htip0 : (s54T nds).tip0 = 412 := rfl
    have g := hm i (Sub.reflZ i) (by omega)
    have n6 := h6.nodeZ (by omega)
    have n7 := h7.nodeZ (by omega)
    refine ⟨fun h => (h1 h).frameZ ⟨by omega, by omega⟩ g, (g _ (Or.inl ⟨by omega, by omega⟩)).trans h2,
      h3.frameZ h5 (fun _ _ _ => g _ (Or.inl ⟨by omega, by omega⟩)) ?_ ?_, h4, h5,
      S54LazyAt.frameZ f6 (by omega) (fun j hj => hm j (Sub.upZ (e := 0) (by omega) hj)) h6,
      S54LazyAt.frameZ f7 (by omega) (fun j hj => hm j (Sub.upZ (e := 1) (by omega) hj)) h7⟩
    · exact fun j hj => hm (2 * i) (Sub.upZ (e := 0) (by omega) (Sub.reflZ _)) (by omega) _
        (Or.inr ⟨⟨by omega, by omega⟩, Or.inl ⟨by omega, by have := n6.room; omega⟩⟩)
    · exact fun j hj => hm (2 * i + 1) (Sub.upZ (e := 1) (by omega) (Sub.reflZ _)) (by omega) _
        (Or.inr ⟨⟨by omega, by omega⟩, Or.inl ⟨by omega, by have := n7.room; omega⟩⟩)
  | .tip _, _, _, _, _, .join .., _, _, _, h => h.elim
  | .join .., _, _, _, _, .tip _, _, _, _, h => h.elim

theorem s54_lazy_push {nds : List (List Node)} {c : Ctx} {u v : MachineState}
    {t : Tr} {i k x : Nat} {st0 : PSt} {e : PEnt}
    (hF : Fits (s54T nds) c t i k x) (hi : 2 ≤ i)
    (h : S54LazyAt (s54T nds) u t i st0.es.length st0) (he : Z.EOk e st0)
    (hc : st0.es.length < t.cap) (hN : S54NodeL (s54T nds) v i (st0.es.length + 1) (st0.es ++ [e]))
    (hw : ∀ a, Tab.sa i + 8 ≤ a → a < Tab.sa i + 32 → v.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a))
    (hm : ∀ j, Sub i j → j ≠ i → j < 824 → ∀ a, S54Own (s54T nds) j a →
      v.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a)) :
    S54LazyAt (s54T nds) v t i (st0.es.length + 1) (Z.push e st0) := by
  cases t with
  | tip r =>
    cases st0 with
    | join => exact h.elim
    | tip es =>
      refine ⟨hN, by simpa [PSt.es, Tr.cap] using hc, fun y hy => ?_⟩
      rcases List.mem_append.mp hy with hy | hy
      · exact h.2.2 y hy
      · rw [List.mem_singleton.mp hy]; exact he
  | join β n tl tr =>
    cases st0 with
    | tip => exact h.elim
    | join es l r st q =>
      obtain ⟨_, h2, h3, h4, h5, h6, h7⟩ := h
      obtain ⟨_, f2, _, _, _, f6, f7⟩ := hF
      have sl : ∀ j, Sub (2 * i) j → Sub i j ∧ j ≠ i := fun j hj => ⟨Sub.upZ (e := 0) (by omega) hj, by have := hj.geZ; omega⟩
      have sr : ∀ j, Sub (2 * i + 1) j → Sub i j ∧ j ≠ i := fun j hj => ⟨Sub.upZ (e := 1) (by omega) hj, by have := hj.geZ; omega⟩
      have n6 := h6.nodeZ (by omega)
      have n7 := h7.nodeZ (by omega)
      refine ⟨fun _ => hN, (hw _ (by omega) (by omega)).trans h2, h3.frameZ h5 hw ?_ ?_, fun y hy => ?_, h5, ?_, ?_⟩
      · exact fun j hj => hm (2 * i) (sl _ (Sub.reflZ _)).1 (by omega) f6.ltZ _
          (Or.inr ⟨⟨by omega, f6.ltZ⟩, Or.inl ⟨by omega, by have := n6.room; omega⟩⟩)
      · exact fun j hj => hm (2 * i + 1) (sr _ (Sub.reflZ _)).1 (by omega) f7.ltZ _
          (Or.inr ⟨⟨by omega, f7.ltZ⟩, Or.inl ⟨by omega, by have := n7.room; omega⟩⟩)
      · rcases List.mem_append.mp hy with hy | hy
        · exact h4 y hy
        · rw [List.mem_singleton.mp hy]; exact he
      · exact S54LazyAt.frameZ f6 (by omega) (fun j hj => hm j (sl j hj).1 (sl j hj).2) h6
      · exact S54LazyAt.frameZ f7 (by omega) (fun j hj => hm j (sr j hj).1 (sr j hj).2) h7

theorem s54_cap_room {nds : List (List Node)} {c : Ctx} {t : Tr} {i k x : Nat}
    (hF : Fits (s54T nds) c t i k x) (hi : 2 ≤ i) : t.cap ≤ (s54T nds).room i := by
  cases t with
  | tip r => rw [Tab.room, if_neg (Nat.not_lt_of_ge hF.1)]; exact hF.2.2.1.le
  | join β n l r => rw [Tab.room, if_pos hF.2.1]; have : n = (s54T nds).cap i := (hF.2.2.1 (by omega)).1; simp only [Tr.cap]; omega

theorem S54NodeD.frame {nds : List (List Node)} {s u : MachineState} {i rd nF : Nat}
    {es : List PEnt} {us : List Nat} (hi : (s54T nds).Nd i)
    (hm : ∀ a, S54Own (s54T nds) i a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a))
    (h : S54NodeD (s54T nds) s i rd es nF us) : S54NodeD (s54T nds) u i rd es nF us := by
  have hr := h.room
  have hmod := (s54_mod_ok nds hi).2.1
  have he : ∀ j < es.length, ∀ z < 24,
      u.getMem (BitVec.ofNat 64 ((s54T nds).eb i + 24 * j + z)) =
      s.getMem (BitVec.ofNat 64 ((s54T nds).eb i + 24 * j + z)) := fun j hj z hz =>
    hm _ (Or.inr ⟨hi, Or.inl ⟨by omega, by omega⟩⟩)
  have hb : ∀ x < (s54T nds).bt i,
      u.getMem (BitVec.ofNat 64 ((s54T nds).ub i + 8 * x)) =
      s.getMem (BitVec.ofNat 64 ((s54T nds).ub i + 8 * x)) := fun x hx =>
    hm _ (Or.inr ⟨hi, Or.inr (.inr ⟨by omega, by change _ < _ + 8 * s54Alloc i; have : x < s54Alloc i := Nat.lt_of_lt_of_le hx hmod; omega⟩)⟩)
  have hb' : ∀ x < (s54T nds).bt i,
      u.getMem (BitVec.ofNat 64 ((s54T nds).lb i + 8 * x)) =
      s.getMem (BitVec.ofNat 64 ((s54T nds).lb i + 8 * x)) := fun x hx =>
    hm _ (Or.inr ⟨hi, Or.inr (.inl ⟨by omega, by change _ < _ + 8 * s54Alloc i; have : x < s54Alloc i := Nat.lt_of_lt_of_le hx hmod; omega⟩)⟩)
  have hc : ∀ f (l : List Nat), (∀ j ∈ l, j < es.length) → Chain f s ((s54T nds).eb i) l →
      Chain f u ((s54T nds).eb i) l := fun f => Chain.frameZ fun j hj => he j hj 16 (by omega)
  refine ⟨(hm _ (Or.inl ⟨le_rfl, by omega⟩)).trans h.cnt,
    (hm _ (Or.inl ⟨by omega, by omega⟩)).trans h.full, hr, h.rdl, h.le,
    Wk.ents_frame he h.ents, h.lt, h.nodup, ?_, fun h4 j hj hr' => ?_, fun h4 x hx => ?_⟩
  · have hu := h.use
    unfold S54UseB at hu ⊢
    split_ifs at hu ⊢
    · have hb0 := hb 0 (s54_mod_ok nds hi).1
      exact ⟨hb0.trans hu.1, hc _ _ h.lt hu.2⟩
    · exact fun x hx => ⟨(hb x hx).trans (hu x hx).1,
        hc _ _ (fun j hj => h.lt j (List.mem_of_mem_filter hj)) (hu x hx).2⟩
  · have := h.nx h4 j hj hr'
    unfold Sr.fld Sr.lw at this ⊢; rw [he j hj 16 (by omega)]; exact this
  · refine ⟨(hb' x hx).trans (h.bk h4 x hx).1, hc _ _ (fun j hj => ?_) (h.bk h4 x hx).2⟩
    have := List.mem_range.mp (List.mem_of_mem_filter hj)
    have := h.rdl; have := h.le; omega

theorem s54_fld_keep {s u : MachineState} {lb eb m rd : Nat} {es es' : List PEnt}
    (h : S54Bkts 32 s lb eb m es (List.range rd)) (h' : S54Bkts 32 u lb eb m es' (List.range rd))
    (hp : es <+: es') (hr : rd ≤ es.length) (hm : 0 < m) :
    ∀ j < rd, fld 32 u eb j = fld 32 s eb j := fun j hj => by
  have hx : (es.getD j default).v.toNat % m < m := Nat.mod_lt _ hm
  have e : inResidue m es' (List.range rd) = inResidue m es (List.range rd) := funext fun x =>
    List.filter_congr fun a ha => by
      have ha := List.mem_range.1 ha
      obtain ⟨z, rfl⟩ := hp
      rw [List.getD_append _ _ _ _ (by omega)]
  have h2 := (h' _ hx).2
  rw [e] at h2
  exact Wk.chain_fld (h _ hx).2 h2 j (List.mem_filter.2 ⟨List.mem_range.2 hj, by simp⟩)

/-! ### 5. `S54AtE`, `S54Sel`, `S54Sel2`, `s54_twins_iff`, `s54_small_of`, `s54_lazy_init` -/

def S54AtE : PSt → Nat → Nat → List PEnt → Prop
  | .tip es, i, j, es' => j = i ∧ es' = es
  | .join es l r _ _, i, j, es' => (j = i ∧ es' = es) ∨ S54AtE l (2 * i) j es' ∨ S54AtE r (2 * i + 1) j es'

theorem S54AtE.nd {T : Tab} {c : Ctx} {s : MachineState} :
    ∀ {t : Tr} {i rd k x j : Nat} {st : PSt} {es : List PEnt},
      Fits T c t i k x → S54LazyAt T s t i rd st → S54AtE st i j es → i ≤ j ∧ j < 2 * T.tip0 ∧ Sub i j
  | .tip _, _, _, _, _, j, .tip _, _, hF, _, ⟨rfl, _⟩ => ⟨le_rfl, hF.2.1, Sub.reflZ _⟩
  | .join .., i, _, _, _, j, .join _ l r _ _, _, hF, hla, h => by
    rcases h with ⟨rfl, _⟩ | hl | hr
    · exact ⟨le_rfl, by have := hF.2.1; omega, Sub.reflZ _⟩
    · obtain ⟨a, b, c⟩ := S54AtE.nd hF.2.2.2.2.2.1 hla.2.2.2.2.2.1 hl
      exact ⟨by omega, b, Sub.upZ (e := 0) (by omega) c⟩
    · obtain ⟨a, b, c⟩ := S54AtE.nd hF.2.2.2.2.2.2 hla.2.2.2.2.2.2 hr
      exact ⟨by omega, b, Sub.upZ (e := 1) (by omega) c⟩
  | .tip _, _, _, _, _, _, .join .., _, _, hla, _ => hla.elim
  | .join .., _, _, _, _, _, .tip _, _, _, hla, _ => hla.elim

private theorem s54_sub_kid {i j : Nat} (h : Sub i j) (hlt : i < j) : Sub (2 * i) j ∨ Sub (2 * i + 1) j := by
  obtain ⟨k, rfl⟩ := h
  cases k with
  | zero => simp at hlt
  | succ k =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    rcases Nat.mod_two_eq_zero_or_one (j / 2 ^ k) with h0 | h1
    · left; exact ⟨k, by omega⟩
    · right; exact ⟨k, by omega⟩

theorem S54AtE.nd' {T : Tab} {c : Ctx} :
    ∀ {t : Tr} {i k x j : Nat} {st : PSt} {es : List PEnt},
      Fits T c t i k x → Wf t st → S54AtE st i j es → i ≤ j ∧ j < 2 * T.tip0 ∧ Sub i j
  | .tip _, _, _, _, j, .tip _, _, hF, _, ⟨rfl, _⟩ => ⟨le_rfl, hF.2.1, Sub.reflZ _⟩
  | .join .., i, _, _, j, .join _ l r _ _, _, hF, hwf, h => by
    rcases h with ⟨rfl, _⟩ | hl | hr
    · exact ⟨le_rfl, by have := hF.2.1; omega, Sub.reflZ _⟩
    · obtain ⟨a, b, c⟩ := S54AtE.nd' hF.2.2.2.2.2.1 hwf.2.2.1 hl
      exact ⟨by omega, b, Sub.upZ (e := 0) (by omega) c⟩
    · obtain ⟨a, b, c⟩ := S54AtE.nd' hF.2.2.2.2.2.2 hwf.2.2.2 hr
      exact ⟨by omega, b, Sub.upZ (e := 1) (by omega) c⟩
  | .tip _, _, _, _, _, .join .., _, _, hwf, _ => hwf.elim
  | .join .., _, _, _, _, .tip _, _, _, hwf, _ => hwf.elim

theorem S54AtE.ex {T : Tab} {c : Ctx} {s : MachineState} :
    ∀ {t : Tr} {i rd k x j : Nat} {st : PSt},
      Fits T c t i k x → S54LazyAt T s t i rd st → Sub i j → j < 2 * T.tip0 → ∃ es, S54AtE st i j es
  | .tip _, i, _, _, _, j, .tip es, hF, _, hij, hj => by
    obtain ⟨m, hm⟩ := hij
    have : j = i := by
      cases m with
      | zero => simpa using hm
      | succ m =>
        have h1 : 2 ≤ 2 ^ (m + 1) := by have := Nat.one_le_two_pow (n := m); omega
        have h2 : j / 2 ^ (m + 1) ≤ j / 2 := Nat.div_le_div_left h1 (by decide)
        have := hF.1; omega
    subst this; exact ⟨es, rfl, rfl⟩
  | .join .., i, _, _, _, j, .join es l r _ _, hF, hla, hij, hj => by
    by_cases hji : j = i
    · subst hji; exact ⟨es, .inl ⟨rfl, rfl⟩⟩
    · rcases s54_sub_kid hij (by have := hij.geZ; omega) with hl | hr
      · obtain ⟨es', hes⟩ := S54AtE.ex hF.2.2.2.2.2.1 hla.2.2.2.2.2.1 hl hj
        exact ⟨es', .inr (.inl hes)⟩
      · obtain ⟨es', hes⟩ := S54AtE.ex hF.2.2.2.2.2.2 hla.2.2.2.2.2.2 hr hj
        exact ⟨es', .inr (.inr hes)⟩
  | .tip _, _, _, _, _, _, .join .., _, hla, _, _ => hla.elim
  | .join .., _, _, _, _, _, .tip _, _, hla, _, _ => hla.elim

theorem S54LazyAt.node {T : Tab} {s : MachineState} :
    ∀ {t : Tr} {i rd j : Nat} {st : PSt} {es : List PEnt},
      1 ≤ i → S54LazyAt T s t i rd st → S54AtE st i j es → 2 ≤ j → ∃ rd', S54NodeL T s j rd' es
  | .tip _, i, rd, j, .tip es, es', hi, hla, h, hj2 => by
    obtain ⟨rfl, rfl⟩ := h; exact ⟨rd, hla.1⟩
  | .join .., i, rd, j, .join es l r _ _, es', hi, hla, h, hj2 => by
    rcases h with ⟨rfl, rfl⟩ | hl | hr
    · exact ⟨rd, hla.1 (by omega)⟩
    · exact S54LazyAt.node (by omega) hla.2.2.2.2.2.1 hl hj2
    · exact S54LazyAt.node (by omega) hla.2.2.2.2.2.2 hr hj2
  | .tip _, _, _, _, .join .., _, _, hla, _, _ => hla.elim
  | .join .., _, _, _, .tip _, _, _, hla, _, _ => hla.elim

theorem S54LazyAt.ent {T : Tab} {s : MachineState} :
    ∀ {t : Tr} {i rd : Nat} {st : PSt},
      2 ≤ i → S54LazyAt T s t i rd st → EntT T s i st
  | .tip _, i, _, .tip es, hi, hla => ⟨hla.1.ents, hla.1.room⟩
  | .join .., i, _, .join es l r _ _, hi, hla =>
    ⟨fun _ => ⟨(hla.1 (by omega)).ents, (hla.1 (by omega)).room⟩,
     S54LazyAt.ent (by omega) hla.2.2.2.2.2.1, S54LazyAt.ent (by omega) hla.2.2.2.2.2.2⟩
  | .tip _, _, _, .join .., _, hla => hla.elim
  | .join .., _, _, .tip _, _, hla => hla.elim

private theorem s54_or48_fields (w : Word) (hus : w.toNat / 2 ^ 48 % 2 ^ 16 = 0 ∨ w.toNat / 2 ^ 48 % 2 ^ 16 = 1) :
    (w ||| 1#64 <<< 48).toNat % 2 ^ 32 = w.toNat % 2 ^ 32 ∧
    (w ||| 1#64 <<< 48).toNat / 2 ^ 32 % 2 ^ 16 = w.toNat / 2 ^ 32 % 2 ^ 16 ∧
    (w ||| 1#64 <<< 48).toNat / 2 ^ 48 % 2 ^ 16 = 1 := by
  have ht : (1#64 <<< 48 : Word).toNat = 2 ^ 48 := rfl
  have h48 : (w ||| 1#64 <<< 48).toNat = w.toNat ||| 2 ^ 48 := by rw [BitVec.toNat_or, ht]
  have hlt := w.isLt
  have hlt' : (w.toNat ||| 2 ^ 48) < 2 ^ 64 := by rw [← h48]; exact BitVec.isLt _
  have hlo : (w.toNat ||| 2 ^ 48) % 2 ^ 48 = w.toNat % 2 ^ 48 := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 48
    · simp only [Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and,
        Nat.testBit_or, Nat.testBit_two_pow, decide_eq_false (by omega : ¬ 48 = k), Bool.or_false]
    · simp only [Nat.testBit_mod_two_pow, decide_eq_false hk, Bool.false_and]
  have htop : (w.toNat ||| 2 ^ 48) / 2 ^ 48 = (w.toNat / 2 ^ 48) ||| 1 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_or, Nat.testBit_div_two_pow, Nat.testBit_or, Nat.testBit_div_two_pow,
      Nat.testBit_two_pow]
    cases k with
    | zero => simp [Nat.testBit_zero]
    | succ k =>
      have hk1 : Nat.testBit 1 (k + 1) = false :=
        Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (Nat.succ_ne_zero k))
      have hne : (48 = k + 1 + 48) ↔ False := ⟨fun h => by omega, False.elim⟩
      simp [hk1, hne]
  have hhi16 : (w.toNat ||| 2 ^ 48) / 2 ^ 48 % 2 ^ 16 = 1 := by
    rw [htop]
    have hm : ((w.toNat / 2 ^ 48) ||| 1) % 2 ^ 16 = ((w.toNat / 2 ^ 48 % 2 ^ 16) ||| 1) := by
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 16
      · simp only [Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and, Nat.testBit_or]
      · simp only [Nat.testBit_mod_two_pow, decide_eq_false hk, Bool.false_and]
        have hl : (w.toNat / 2 ^ 48 % 2 ^ 16 ||| 1) < 2 ^ 16 := by
          rcases hus with h | h <;> rw [h] <;> decide
        exact (Nat.testBit_lt_two_pow (hl.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm
    rw [hm]
    rcases hus with h | h <;> rw [h] <;> decide
  refine ⟨?_, ?_, hhi16⟩
  · rw [h48, show (w.toNat ||| 2 ^ 48) % 2 ^ 32 = (w.toNat ||| 2 ^ 48) % 2 ^ 48 % 2 ^ 32 by omega, hlo]; omega
  · rw [h48, show (w.toNat ||| 2 ^ 48) / 2 ^ 32 % 2 ^ 16 = (w.toNat ||| 2 ^ 48) % 2 ^ 48 / 2 ^ 32 by omega, hlo]; omega

private theorem s54_chain32_frame {eb : Nat} {s u : MachineState} :
    ∀ {l : List Nat}, (∀ y ∈ l, fld 32 u eb y = fld 32 s eb y) → Chain 32 s eb l → Chain 32 u eb l
  | [], _, _ => trivial
  | y :: l, hf, ⟨h1, h2⟩ =>
    ⟨(hf y List.mem_cons_self).trans h1,
     s54_chain32_frame (fun k hk => hf k (List.mem_cons_of_mem _ hk)) h2⟩

private theorem S54AtE.self (st : PSt) (i : Nat) : S54AtE st i i st.es := by
  cases st <;> [exact ⟨rfl, rfl⟩; exact .inl ⟨rfl, rfl⟩]

theorem S54LazyAt.mark {nds : List (List Node)} {s u : MachineState} :
    ∀ {t : Tr} {i rd : Nat} {st : PSt},
      1 ≤ i → (∀ r, t = .tip r → 2 ≤ i) → S54LazyAt (s54T nds) s t i rd st →
      (∀ j es, S54AtE st i j es →
        (∀ z < 32, u.getMem (BitVec.ofNat 64 (Tab.sa j + z)) = s.getMem (BitVec.ofNat 64 (Tab.sa j + z))) ∧
        (2 ≤ j → (∀ y < es.length,
            u.getMem (BitVec.ofNat 64 ((s54T nds).eb j + 24 * y)) = s.getMem (BitVec.ofNat 64 ((s54T nds).eb j + 24 * y)) ∧
            u.getMem (BitVec.ofNat 64 ((s54T nds).eb j + 24 * y + 8)) = s.getMem (BitVec.ofNat 64 ((s54T nds).eb j + 24 * y + 8)) ∧
            (u.getMem (BitVec.ofNat 64 ((s54T nds).eb j + 24 * y + 16)) = s.getMem (BitVec.ofNat 64 ((s54T nds).eb j + 24 * y + 16)) ∨
             u.getMem (BitVec.ofNat 64 ((s54T nds).eb j + 24 * y + 16)) = s.getMem (BitVec.ofNat 64 ((s54T nds).eb j + 24 * y + 16)) ||| (1#64 <<< 48) ∧ Twin es y)) ∧
          (∀ y < (s54T nds).bt j, u.getMem (BitVec.ofNat 64 ((s54T nds).lb j + 8 * y)) = s.getMem (BitVec.ofNat 64 ((s54T nds).lb j + 8 * y))))) →
      S54LazyAt (s54T nds) u t i rd st
  | .tip r, i, rd, .tip es, _, htip, hla, hm => by
    have hi2 : 2 ≤ i := htip r rfl
    obtain ⟨N, h2, h3⟩ := hla
    obtain ⟨hsa, hrest⟩ := hm i es ⟨rfl, rfl⟩
    obtain ⟨heb, hlb⟩ := hrest hi2
    have f32 : ∀ y < es.length, Sr.fld 32 u ((s54T nds).eb i) y = Sr.fld 32 s ((s54T nds).eb i) y := fun y hy => by
      rcases (heb y hy).2.2 with h | ⟨h, _⟩
      · unfold Sr.fld Sr.lw; rw [h]
      · have hus : (s.getMem (BitVec.ofNat 64 ((s54T nds).eb i + 24 * y + 16))).toNat / 2 ^ 48 % 2 ^ 16 = 0 ∨
            (s.getMem (BitVec.ofNat 64 ((s54T nds).eb i + 24 * y + 16))).toNat / 2 ^ 48 % 2 ^ 16 = 1 := by
          rcases N.us y hy with hu | ⟨hu, _⟩ <;> [left; right] <;> exact hu
        unfold Sr.fld Sr.lw; rw [h]; exact (s54_or48_fields _ hus).2.1
    refine ⟨⟨(hsa 0 (by decide)).trans N.cnt, N.room, N.le, fun y hy => ?_,
      fun y hy h' => (f32 y hy).trans (N.nx y hy h'), fun y hy => ?_, fun x hx => ?_⟩, h2, h3⟩
    · obtain ⟨⟨a0, a1, a2⟩, a3, a4⟩ := N.ents y hy
      rcases (heb y hy).2.2 with h | ⟨h, _⟩
      · exact ⟨⟨(heb y hy).1.trans a0, (heb y hy).2.1.trans a1, a2⟩, by unfold Sr.lw; rw [h]; exact a3, a4⟩
      · have hus : (s.getMem (BitVec.ofNat 64 ((s54T nds).eb i + 24 * y + 16))).toNat / 2 ^ 48 % 2 ^ 16 = 0 ∨
            (s.getMem (BitVec.ofNat 64 ((s54T nds).eb i + 24 * y + 16))).toNat / 2 ^ 48 % 2 ^ 16 = 1 := by
          rcases N.us y hy with hu | ⟨hu, _⟩ <;> [left; right] <;> exact hu
        exact ⟨⟨(heb y hy).1.trans a0, (heb y hy).2.1.trans a1, a2⟩, by unfold Sr.lw; rw [h]; exact (s54_or48_fields _ hus).1.trans a3, a4⟩
    · rcases (heb y hy).2.2 with h | ⟨h, htw⟩
      · unfold Sr.fld Sr.lw at *; rw [h]; exact N.us y hy
      · have hus : (s.getMem (BitVec.ofNat 64 ((s54T nds).eb i + 24 * y + 16))).toNat / 2 ^ 48 % 2 ^ 16 = 0 ∨
            (s.getMem (BitVec.ofNat 64 ((s54T nds).eb i + 24 * y + 16))).toNat / 2 ^ 48 % 2 ^ 16 = 1 := by
          rcases N.us y hy with hu | ⟨hu, _⟩ <;> [left; right] <;> exact hu
        right; exact ⟨by unfold Sr.fld Sr.lw; rw [h]; exact (s54_or48_fields _ hus).2.2, htw⟩
    · obtain ⟨b1, b2⟩ := N.bk x hx
      exact ⟨(hlb x hx).trans b1, s54_chain32_frame (fun y hy => f32 y ((List.mem_range.mp (List.mem_of_mem_filter hy)).trans_le N.le)) b2⟩
  | .join β n tl tr, i, rd, .join es l r st q, hi, _, hla, hm => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hla
    obtain ⟨hsa, hrest⟩ := hm i es (.inl ⟨rfl, rfl⟩)
    have kid_f32 : ∀ (c : Nat) (st' : PSt) (t' : Tr),
        S54LazyAt (s54T nds) s t' c (if c = 2 * i then min ((st + 1) / 2) l.es.length else min (st / 2) r.es.length) st' →
        2 ≤ c → (∀ y < st'.es.length,
          u.getMem (BitVec.ofNat 64 ((s54T nds).eb c + 24 * y)) = s.getMem (BitVec.ofNat 64 ((s54T nds).eb c + 24 * y)) ∧
          u.getMem (BitVec.ofNat 64 ((s54T nds).eb c + 24 * y + 8)) = s.getMem (BitVec.ofNat 64 ((s54T nds).eb c + 24 * y + 8)) ∧
          (u.getMem (BitVec.ofNat 64 ((s54T nds).eb c + 24 * y + 16)) = s.getMem (BitVec.ofNat 64 ((s54T nds).eb c + 24 * y + 16)) ∨
           u.getMem (BitVec.ofNat 64 ((s54T nds).eb c + 24 * y + 16)) = s.getMem (BitVec.ofNat 64 ((s54T nds).eb c + 24 * y + 16)) ||| (1#64 <<< 48) ∧ Twin st'.es y)) →
        ∀ y < st'.es.length, Sr.fld 32 u ((s54T nds).eb c) y = Sr.fld 32 s ((s54T nds).eb c) y := by
      intro c st' t' lac hc heb y hy
      have Nc := lac.nodeZ (by omega)
      rcases (heb y hy).2.2 with h | ⟨h, _⟩
      · unfold Sr.fld Sr.lw; rw [h]
      · have hus : (s.getMem (BitVec.ofNat 64 ((s54T nds).eb c + 24 * y + 16))).toNat / 2 ^ 48 % 2 ^ 16 = 0 ∨
            (s.getMem (BitVec.ofNat 64 ((s54T nds).eb c + 24 * y + 16))).toNat / 2 ^ 48 % 2 ^ 16 = 1 := by
          rcases Nc.us y hy with hu | ⟨hu, _⟩ <;> [left; right] <;> exact hu
        unfold Sr.fld Sr.lw; rw [h]; exact (s54_or48_fields _ hus).2.1
    have hwait : WaitAt (s54T nds) u i st q := by
      obtain ⟨e0, ps, hqw, w1, w2, w3⟩ := h3
      refine ⟨e0, ps, hqw, (hsa 16 (by decide)).trans w1, (hsa 24 (by decide)).trans w2, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one st with h0 | h0
      · rw [h0] at w3 ⊢
        have hc6 := (hm (2 * i) l.es (.inr (.inl (S54AtE.self l (2 * i))))).2 (by omega) |>.1
        have hf6 := kid_f32 (2 * i) l tl (by simpa using h6) (by omega) hc6
        exact s54_chain32_frame (fun y hy => hf6 y (by
          exact (h5 (y, e0) (by rw [hqw]; exact List.mem_map.mpr ⟨y, hy, by simp [h0]⟩)).1)) w3
      · rw [h0] at w3 ⊢
        have hc7 := (hm (2 * i + 1) r.es (.inr (.inr (S54AtE.self r (2 * i + 1))))).2 (by omega) |>.1
        have hf7 := kid_f32 (2 * i + 1) r tr (by simpa [show ¬ 2 * i + 1 = 2 * i by omega] using h7) (by omega) hc7
        exact s54_chain32_frame (fun y hy => hf7 y (by
          exact (h5 (e0, y) (by rw [hqw]; exact List.mem_map.mpr ⟨y, hy, by simp [h0]⟩)).2)) w3
    refine ⟨fun hi1 => ?_, (hsa 8 (by decide)).trans h2, hwait, h4, h5,
      S54LazyAt.mark (by omega) (fun _ _ => by omega) h6 (fun j es' hj => hm j es' (.inr (.inl hj))),
      S54LazyAt.mark (by omega) (fun _ _ => by omega) h7 (fun j es' hj => hm j es' (.inr (.inr hj)))⟩
    have N := h1 hi1
    have hi2 : 2 ≤ i := by omega
    obtain ⟨heb, hlb⟩ := hrest hi2
    have f32 : ∀ y < es.length, Sr.fld 32 u ((s54T nds).eb i) y = Sr.fld 32 s ((s54T nds).eb i) y := fun y hy => by
      rcases (heb y hy).2.2 with h | ⟨h, _⟩
      · unfold Sr.fld Sr.lw; rw [h]
      · have hus : (s.getMem (BitVec.ofNat 64 ((s54T nds).eb i + 24 * y + 16))).toNat / 2 ^ 48 % 2 ^ 16 = 0 ∨
            (s.getMem (BitVec.ofNat 64 ((s54T nds).eb i + 24 * y + 16))).toNat / 2 ^ 48 % 2 ^ 16 = 1 := by
          rcases N.us y hy with hu | ⟨hu, _⟩ <;> [left; right] <;> exact hu
        unfold Sr.fld Sr.lw; rw [h]; exact (s54_or48_fields _ hus).2.1
    refine ⟨(hsa 0 (by decide)).trans N.cnt, N.room, N.le, fun y hy => ?_,
      fun y hy h' => (f32 y hy).trans (N.nx y hy h'), fun y hy => ?_, fun x hx => ?_⟩
    · obtain ⟨⟨a0, a1, a2⟩, a3, a4⟩ := N.ents y hy
      rcases (heb y hy).2.2 with h | ⟨h, _⟩
      · exact ⟨⟨(heb y hy).1.trans a0, (heb y hy).2.1.trans a1, a2⟩, by unfold Sr.lw; rw [h]; exact a3, a4⟩
      · have hus : (s.getMem (BitVec.ofNat 64 ((s54T nds).eb i + 24 * y + 16))).toNat / 2 ^ 48 % 2 ^ 16 = 0 ∨
            (s.getMem (BitVec.ofNat 64 ((s54T nds).eb i + 24 * y + 16))).toNat / 2 ^ 48 % 2 ^ 16 = 1 := by
          rcases N.us y hy with hu | ⟨hu, _⟩ <;> [left; right] <;> exact hu
        exact ⟨⟨(heb y hy).1.trans a0, (heb y hy).2.1.trans a1, a2⟩, by unfold Sr.lw; rw [h]; exact (s54_or48_fields _ hus).1.trans a3, a4⟩
    · rcases (heb y hy).2.2 with h | ⟨h, htw⟩
      · unfold Sr.fld Sr.lw at *; rw [h]; exact N.us y hy
      · have hus : (s.getMem (BitVec.ofNat 64 ((s54T nds).eb i + 24 * y + 16))).toNat / 2 ^ 48 % 2 ^ 16 = 0 ∨
            (s.getMem (BitVec.ofNat 64 ((s54T nds).eb i + 24 * y + 16))).toNat / 2 ^ 48 % 2 ^ 16 = 1 := by
          rcases N.us y hy with hu | ⟨hu, _⟩ <;> [left; right] <;> exact hu
        right; exact ⟨by unfold Sr.fld Sr.lw; rw [h]; exact (s54_or48_fields _ hus).2.2, htw⟩
    · obtain ⟨b1, b2⟩ := N.bk x hx
      exact ⟨(hlb x hx).trans b1, s54_chain32_frame (fun y hy => f32 y ((List.mem_range.mp (List.mem_of_mem_filter hy)).trans_le N.le)) b2⟩
  | .tip _, _, _, .join .., _, _, hla, _ => hla.elim
  | .join .., _, _, .tip _, _, _, hla, _ => hla.elim

private theorem s54_lazy_init_aux {nds : List (List Node)} {s : MachineState}
    (hz : ∀ a : Word, 0x110000 ≤ a.toNat → a.toNat < S54_TAB_HI → s.getMem a = 0#64) :
    ∀ (t : Tr) (i x : Nat), 1 ≤ i → i < 824 → (∀ r, t = .tip r → 2 ≤ i) →
      Fits (s54T nds) (htCtx 3 0 nds) t i (htHeight 3 - i.log2) x →
      S54LazyAt (s54T nds) s t i 0 (PSt.init t)
  | .tip r, i, x, h1, hi2, htip, hF => by
    have hi : 2 ≤ i := htip r rfl
    have nd : (s54T nds).Nd i := ⟨hi, hi2⟩
    have hm := s54_mod_ok nds nd
    have hl := s54_lb_ok nds nd
    have hM : MEMORY_BYTES = 2 ^ 24 := rfl
    have htip0 : (s54T nds).tip0 = 412 := rfl
    have hsa_ok : ∀ off, off < 32 → 0x110000 ≤ (BitVec.ofNat 64 (Tab.sa i + off)).toNat ∧
        (BitVec.ofNat 64 (Tab.sa i + off)).toNat < S54_TAB_HI := fun off hoff => by
      simp only [Tab.sa, S54_TAB_HI] at *; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    refine ⟨⟨hz _ (hsa_ok 0 (by decide)).1 (hsa_ok 0 (by decide)).2,
      by simp [PSt.init], le_rfl, fun j hj => by simp [PSt.init] at hj,
      fun j hj _ => by simp [PSt.init] at hj, fun j hj => by simp [PSt.init] at hj,
      fun z hz' => ?_⟩, Nat.zero_le r, fun _ h => by simp [PSt.init] at h⟩
    have : inResidue ((s54T nds).bt i) [] (List.range 0) z = [] := by simp [inResidue]
    rw [this]
    have hlt_mem : (s54T nds).lb i + 8 * z < MEMORY_BYTES := by
      have hmod := hm.2.1; change z < s54Mod i at hz'; have : z < s54Alloc i := Nat.lt_of_lt_of_le hz' hmod
      have := hl.2.2.2; simp only [S54_TAB_HI] at *; omega
    refine ⟨hz _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; have := hl.2.2.1; simp only [S54_TAB_LO] at *; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]
          have hmod := hm.2.1; change z < s54Mod i at hz'; have : z < s54Alloc i := Nat.lt_of_lt_of_le hz' hmod
          have := hl.2.2.2; simp only [S54_TAB_HI] at *; omega), trivial⟩
  | .join β n tl tr, i, x, h1, hi2, _, hF => by
    obtain ⟨_, f2, _, _, _, fl, fr⟩ := hF
    change i < 412 at f2
    have htl : (∀ r, tl = .tip r → 2 ≤ 2 * i) := fun _ _ => by omega
    have htr : (∀ r, tr = .tip r → 2 ≤ 2 * i + 1) := fun _ _ => by omega
    have hlog0 : (2 * i).log2 = i.log2 + 1 := Wk.log2_kid (e := 0) h1 (by decide)
    have hlog1 : (2 * i + 1).log2 = i.log2 + 1 := Wk.log2_kid (e := 1) h1 (by decide)
    have hM : MEMORY_BYTES = 2 ^ 24 := rfl
    have hsa_ok : ∀ off, off < 32 → 0x110000 ≤ (BitVec.ofNat 64 (Tab.sa i + off)).toNat ∧
        (BitVec.ofNat 64 (Tab.sa i + off)).toNat < S54_TAB_HI := fun off hoff => by
      simp only [Tab.sa, S54_TAB_HI] at *; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    refine ⟨fun hi => ?_, hz _ (hsa_ok 8 (by decide)).1 (hsa_ok 8 (by decide)).2,
      ⟨0, [], rfl, hz _ (hsa_ok 16 (by decide)).1 (hsa_ok 16 (by decide)).2,
       hz _ (hsa_ok 24 (by decide)).1 (hsa_ok 24 (by decide)).2, trivial⟩,
      fun _ h => by simp [PSt.init] at h, fun _ h => by simp [PSt.init] at h, ?_, ?_⟩
    · have nd : (s54T nds).Nd i := ⟨by omega, hi2⟩
      have hm := s54_mod_ok nds nd
      have hl := s54_lb_ok nds nd
      refine ⟨hz _ (hsa_ok 0 (by decide)).1 (hsa_ok 0 (by decide)).2,
        by simp [PSt.init], le_rfl, fun j hj => by simp [PSt.init] at hj,
        fun j hj _ => by simp [PSt.init] at hj, fun j hj => by simp [PSt.init] at hj,
        fun z hz' => ?_⟩
      have : inResidue ((s54T nds).bt i) [] (List.range 0) z = [] := by simp [inResidue]
      rw [this]
      have hlt_mem : (s54T nds).lb i + 8 * z < MEMORY_BYTES := by
        have hmod := hm.2.1; change z < s54Mod i at hz'; have : z < s54Alloc i := Nat.lt_of_lt_of_le hz' hmod
        have := hl.2.2.2; simp only [S54_TAB_HI] at *; omega
      refine ⟨hz _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; have := hl.2.2.1; simp only [S54_TAB_LO] at *; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]
            have hmod := hm.2.1; change z < s54Mod i at hz'; have : z < s54Alloc i := Nat.lt_of_lt_of_le hz' hmod
            have := hl.2.2.2; simp only [S54_TAB_HI] at *; omega), trivial⟩
    · simp only [PSt.init, PSt.es, List.length_nil, Nat.zero_add, Nat.zero_div, min_self]
      have fl' : Fits (s54T nds) (htCtx 3 0 nds) tl (2 * i) (htHeight 3 - (2 * i).log2) (2 * x) := by
        rw [hlog0, show htHeight 3 - (i.log2 + 1) = (htHeight 3 - i.log2) - 1 by omega]; exact fl
      exact s54_lazy_init_aux hz tl (2 * i) (2 * x) (by omega)
        (by have := fl.ltZ; change 2 * i < 2 * 412 at this; omega) htl fl'
    · simp only [PSt.init, PSt.es, List.length_nil, Nat.zero_div, min_self]
      have fr' : Fits (s54T nds) (htCtx 3 0 nds) tr (2 * i + 1) (htHeight 3 - (2 * i + 1).log2) (2 * x + 1) := by
        rw [hlog1, show htHeight 3 - (i.log2 + 1) = (htHeight 3 - i.log2) - 1 by omega]; exact fr
      exact s54_lazy_init_aux hz tr (2 * i + 1) (2 * x + 1) (by omega)
        (by have := fr.ltZ; change 2 * i + 1 < 2 * 412 at this; omega) htr fr'

theorem s54_lazy_init {nds : List (List Node)} {s : MachineState} {β n : Nat} {tl tr : Tr}
    (hz : ∀ a : Word, 0x110000 ≤ a.toNat → a.toNat < S54_TAB_HI → s.getMem a = 0#64)
    (hF : Fits (s54T nds) (htCtx 3 0 nds) (.join β n tl tr) 1 (htHeight 3) 0) :
    S54LazyAt (s54T nds) s (.join β n tl tr) 1 0 (PSt.init (.join β n tl tr)) :=
  s54_lazy_init_aux hz (.join β n tl tr) 1 0 le_rfl (by decide) (fun _ h => by cases h) hF

theorem s54_twins_iff : ∀ (st : PSt) (i : Nat),
    st.twins = false ↔ ∀ j es, S54AtE st i j es → (es.map PEnt.v).Nodup
  | .tip es, i => by
    simp only [PSt.twins, S54AtE, Bool.not_eq_false', decide_eq_true_eq]
    exact ⟨fun h j es' ⟨rfl, rfl⟩ => h, fun h => h i es ⟨rfl, rfl⟩⟩
  | .join es l r _ _, i => by
    simp only [PSt.twins, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq]
    constructor
    · rintro ⟨⟨he, hl⟩, hr⟩ j es' (⟨rfl, rfl⟩ | h1 | h2)
      · exact he
      · exact (s54_twins_iff l (2 * i)).mp hl j es' h1
      · exact (s54_twins_iff r (2 * i + 1)).mp hr j es' h2
    · intro h
      exact ⟨⟨h i es (.inl ⟨rfl, rfl⟩),
              (s54_twins_iff l (2 * i)).mpr fun j es' hj => h j es' (.inr (.inl hj))⟩,
             (s54_twins_iff r (2 * i + 1)).mpr fun j es' hj => h j es' (.inr (.inr hj))⟩

theorem s54_small_of {nds : List (List Node)} {c : Ctx} :
    ∀ {t : Tr} {i k x : Nat} {st : PSt},
      Fits (s54T nds) c t i k x → 2 ≤ i → Even t st →
      ∀ j es, S54AtE st i j es → es.length ≤ Top.cc (s54T nds) j
  | .tip r, i, _, _, .tip es, hF, _, hev, j, es', h => by
    obtain ⟨rfl, rfl⟩ := h
    rw [Top.cc, if_neg (Nat.not_lt_of_ge hF.1), ← hF.2.2.1]; exact hev
  | .join .., i, _, _, .join es l r _ _, hF, hi, hev, j, es', h => by
    rcases h with ⟨rfl, rfl⟩ | hl | hr
    · rw [Top.cc, if_pos hF.2.1, ← (hF.2.2.1 (by omega)).1]; exact hev.1
    · exact s54_small_of hF.2.2.2.2.2.1 (by omega) hev.2.2.2.1 j es' hl
    · exact s54_small_of hF.2.2.2.2.2.2 (by omega) hev.2.2.2.2 j es' hr
  | .tip _, _, _, _, .join .., _, _, hev, _, _, _ => hev.elim
  | .join .., _, _, _, .tip _, _, _, hev, _, _, _ => hev.elim

def S54Sel : PSt → Nat → Nat → Nat → Nat → PEnt → Prop
  | .tip es, i, x0, j, y, e => j = i ∧ y = x0 ∧ y < es.length ∧ e = es.getD y default
  | .join es l r _ _, i, x0, j, y, e =>
    (j = i ∧ y = x0 ∧ y < es.length ∧ e = es.getD y default) ∨
    (x0 < es.length ∧ let e0 := es.getD x0 default;
      S54Sel l (2 * i) e0.li j y e ∨ S54Sel r (2 * i + 1) e0.ri j y e)

def S54Sel2 (l r : PSt) (x1 x2 j y : Nat) (e : PEnt) : Prop :=
  S54Sel l 2 x1 j y e ∨ S54Sel r 3 x2 j y e

theorem S54Sel.ex {T : Tab} {c : Ctx} :
    ∀ {t : Tr} {i k x j x0 : Nat} {st : PSt},
      Fits T c t i k x → Wf t st → Sub i j → j < 2 * T.tip0 → x0 < st.es.length →
      ∃ y e, S54Sel st i x0 j y e
  | .tip r, i, _, _, j, x0, .tip es, hF, _, hij, _, hx0 => by
    obtain ⟨m, hm⟩ := hij
    have hji : j = i := by
      cases m with
      | zero => simpa using hm
      | succ m =>
        have h1 : 2 ≤ 2 ^ (m + 1) := by have := Nat.one_le_two_pow (n := m); omega
        have h2 : j / 2 ^ (m + 1) ≤ j / 2 := Nat.div_le_div_left h1 (by decide)
        have := hF.1; omega
    subst hji
    exact ⟨x0, es.getD x0 default, rfl, rfl, hx0, rfl⟩
  | .join .., i, _, _, j, x0, .join es l r _ _, hF, hwf, hij, hj, hx0 => by
    by_cases hji : j = i
    · subst hji; exact ⟨x0, es.getD x0 default, .inl ⟨rfl, rfl, hx0, rfl⟩⟩
    · have hlir := hwf.1 (es.getD x0 default) (getD_mem hx0)
      rcases s54_sub_kid hij (by have := hij.geZ; omega) with hl | hr
      · obtain ⟨y, e, hs⟩ := S54Sel.ex hF.2.2.2.2.2.1 hwf.2.2.1 hl hj hlir.2.1
        exact ⟨y, e, .inr ⟨hx0, .inl hs⟩⟩
      · obtain ⟨y, e, hs⟩ := S54Sel.ex hF.2.2.2.2.2.2 hwf.2.2.2 hr hj hlir.2.2
        exact ⟨y, e, .inr ⟨hx0, .inr hs⟩⟩
  | .tip _, _, _, _, _, _, .join .., _, hwf, _, _, _ => hwf.elim
  | .join .., _, _, _, _, _, .tip _, _, hwf, _, _, _ => hwf.elim

theorem S54Sel.up : ∀ {st : PSt} {i x0 j y : Nat} {e : PEnt},
    1 ≤ i → S54Sel st i x0 j y e →
    (j = i ∧ y = x0) ∨ ∃ y0 e0, S54Sel st i x0 (j / 2) y0 e0 ∧ y = if j % 2 = 0 then e0.li else e0.ri
  | .tip es, i, x0, j, y, e, _, h => .inl ⟨h.1, h.2.1⟩
  | .join es l r _ _, i, x0, j, y, e, hi, h => by
    rcases h with ⟨rfl, rfl, _⟩ | ⟨hx0, hl | hr⟩
    · exact .inl ⟨rfl, rfl⟩
    · rcases S54Sel.up (by omega) hl with ⟨rfl, rfl⟩ | ⟨y0, e0, h1, h2⟩
      · exact .inr ⟨x0, es.getD x0 default, .inl ⟨by omega, rfl, hx0, rfl⟩, by simp⟩
      · exact .inr ⟨y0, e0, .inr ⟨hx0, .inl h1⟩, h2⟩
    · rcases S54Sel.up (by omega) hr with ⟨rfl, rfl⟩ | ⟨y0, e0, h1, h2⟩
      · exact .inr ⟨x0, es.getD x0 default, .inl ⟨by omega, rfl, hx0, rfl⟩, by simp⟩
      · exact .inr ⟨y0, e0, .inr ⟨hx0, .inr h1⟩, h2⟩

structure S54PSrc (T : Tab) (c : Ctx) (tl tr : Tr) (k : Nat) (l r : PSt) (x1 x2 : Nat)
    (s : MachineState) : Prop where
  fl : Fits T c tl 2 k 0
  fr : Fits T c tr 3 k 1
  wl : Wf tl l
  wr : Wf tr r
  hx1 : x1 < l.es.length
  hx2 : x2 < r.es.length
  el : EntT T s 2 l
  er : EntT T s 3 r

private theorem S54Sel.at_ent {T : Tab} {c : Ctx} {s : MachineState} :
    ∀ {t : Tr} {i k x j x0 y : Nat} {st : PSt} {e : PEnt},
      Fits T c t i k x → Wf t st → 2 ≤ i → EntT T s i st → S54Sel st i x0 j y e →
      T.Nd j ∧ EntAt s (T.eb j) y e ∧ y < T.room j
  | .tip r, i, _, _, j, x0, y, .tip es, e, hF, _, hi, hE, h => by
    obtain ⟨rfl, rfl, hy, rfl⟩ := h
    exact ⟨⟨hi, hF.2.1⟩, hE.1 y hy, hy.trans_le hE.2⟩
  | .join .., i, _, _, j, x0, y, .join es l r _ _, e, hF, hwf, hi, hE, h => by
    rcases h with ⟨rfl, rfl, hy, rfl⟩ | ⟨_, hl | hr⟩
    · have h1 := hE.1 (by omega)
      exact ⟨⟨hi, by have := hF.2.1; omega⟩, h1.1 y hy, hy.trans_le h1.2⟩
    · exact S54Sel.at_ent hF.2.2.2.2.2.1 hwf.2.2.1 (by omega) hE.2.1 hl
    · exact S54Sel.at_ent hF.2.2.2.2.2.2 hwf.2.2.2 (by omega) hE.2.2 hr
  | .tip _, _, _, _, _, _, _, .join .., _, _, hwf, _, _, _ => hwf.elim
  | .join .., _, _, _, _, _, _, .tip _, _, _, hwf, _, _, _ => hwf.elim

theorem S54PSrc.at {nds : List (List Node)} {c : Ctx} {tl tr : Tr} {k : Nat} {l r : PSt}
    {x1 x2 j y : Nat} {e : PEnt} {s : MachineState}
    (P : S54PSrc (s54T nds) c tl tr k l r x1 x2 s) (h : S54Sel2 l r x1 x2 j y e) :
    (s54T nds).Nd j ∧ EntAt s ((s54T nds).eb j) y e ∧ y < (s54T nds).room j := by
  rcases h with hl | hr
  · exact S54Sel.at_ent P.fl P.wl (by decide) P.el hl
  · exact S54Sel.at_ent P.fr P.wr (by decide) P.er hr

private theorem s54_entT_out {nds : List (List Node)} {c : Ctx} {s u : MachineState} {rs : List (Nat × Nat)}
    (ho : MemEqOutside rs s u) (hdisj : ∀ r ∈ rs, r.2 ≤ 0x190000 ∨ S54_ENT_HI ≤ r.1) :
    ∀ {t : Tr} {i k x : Nat} {st : PSt},
      Fits (s54T nds) c t i k x → Wf t st → 2 ≤ i → EntT (s54T nds) s i st → EntT (s54T nds) u i st
  | .tip r, i, _, _, .tip es, hF, _, hi, hE => by
    have heb := s54_eb_ok nds ⟨hi, hF.2.1⟩
    have hM : MEMORY_BYTES = 2 ^ 24 := rfl
    refine ⟨Wk.ents_frame (fun y hy z hz => ho _ fun r hr => by
      rw [bv_ofNat_toNat_of_lt (by have := hE.2; simp only [S54_ENT_HI] at *; omega)]
      rcases hdisj r hr with h | h <;> have := hE.2 <;> simp only [S54_ENT_HI] at * <;> omega) hE.1, hE.2⟩
  | .join .., i, _, _, .join es l r _ _, hF, hwf, hi, hE => by
    have heb := s54_eb_ok nds ⟨hi, by have := hF.2.1; omega⟩
    have hM : MEMORY_BYTES = 2 ^ 24 := rfl
    refine ⟨fun _ => ⟨Wk.ents_frame (fun y hy z hz => ho _ fun r' hr' => by
      have := (hE.1 (by omega)).2
      rw [bv_ofNat_toNat_of_lt (by simp only [S54_ENT_HI] at *; omega)]
      rcases hdisj r' hr' with h | h <;> simp only [S54_ENT_HI] at * <;> omega) (hE.1 (by omega)).1, (hE.1 (by omega)).2⟩,
      s54_entT_out ho hdisj hF.2.2.2.2.2.1 hwf.2.2.1 (by omega) hE.2.1,
      s54_entT_out ho hdisj hF.2.2.2.2.2.2 hwf.2.2.2 (by omega) hE.2.2⟩
  | .tip _, _, _, _, .join .., _, hwf, _, _ => hwf.elim
  | .join .., _, _, _, .tip _, _, hwf, _, _ => hwf.elim

theorem S54PSrc.out {nds : List (List Node)} {c : Ctx} {tl tr : Tr} {k : Nat} {l r : PSt}
    {x1 x2 : Nat} {s u : MachineState} {rs : List (Nat × Nat)}
    (P : S54PSrc (s54T nds) c tl tr k l r x1 x2 s)
    (ho : MemEqOutside rs s u)
    (hdisj : ∀ r ∈ rs, r.2 ≤ 0x190000 ∨ S54_ENT_HI ≤ r.1) :
    S54PSrc (s54T nds) c tl tr k l r x1 x2 u :=
  ⟨P.fl, P.fr, P.wl, P.wr, P.hx1, P.hx2,
   s54_entT_out ho hdisj P.fl P.wl (by decide) P.el,
   s54_entT_out ho hdisj P.fr P.wr (by decide) P.er⟩

end ShrincsGolfCandidate.S2769.Machine.S54Kg
end

/-! ## Formerly module `ShrincsGolfCandidate.Match.Machine.S54KgSearchA` -/
section
set_option Elab.async false

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolfCandidate.S2769.Top

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

/-! ### Budgeted simulation (`AmtS`) -/

def AmtS (s : MachineState) {α : Type} (i : OracleComp HashSpec α) (K : Nat)
    (Q : MachineState → α → Nat → Nat → Prop) : Prop :=
  SafeSimRun s54KgImage s i K fun t a c => ∃ k ≤ K, c.steps ≤ k ∧ Q t a k c.blocks

variable {α β : Type} {s t : MachineState}

theorem AmtS.mono {i : OracleComp HashSpec α} {K K' : Nat} {Q Q' : MachineState → α → Nat → Nat → Prop}
    (h : AmtS s i K Q) (hK : K ≤ K') (hQ : ∀ t a k n, k ≤ K → Q t a k n → Q' t a k n) : AmtS s i K' Q' :=
  SafeSimRun.conseq h hK fun t a _ ⟨k, h0, h1, h3⟩ _ => ⟨k, h0.trans hK, h1, hQ t a k _ h0 h3⟩

theorem AmtS.pure {a : α} {K : Nat} {Q : MachineState → α → Nat → Nat → Prop} (h : Q s a 0 0) :
    AmtS s (pure a) K Q :=
  (SafeSimRun.of_steps_val a (SafeSteps.refl s)).conseq (Nat.zero_le K) fun t b c ⟨ht, hb, hc⟩ _ => by
    subst ht hb hc; exact ⟨0, Nat.zero_le _, le_rfl, h⟩

theorem AmtS.steps {n cyc k1 : Nat} {i : OracleComp HashSpec α} {K : Nat}
    {Q : MachineState → α → Nat → Nat → Prop} (hs : SafeSteps s54KgImage s n cyc t) (h1 : n ≤ k1)
    (h : AmtS t i K fun u a k m => Q u a (k1 + k) m) : AmtS s i (k1 + K) Q :=
  (SafeSimRun.steps_then hs h).conseq (by omega) fun u a c ⟨c', ⟨k, h3, h4, hq⟩, _, hc⟩ _ => by
    subst hc; exact ⟨k1 + k, by omega, by simp only [ExecCost.add]; omega, by simpa [ExecCost.add] using hq⟩

theorem AmtS.bind {i : OracleComp HashSpec α} {j : α → OracleComp HashSpec β} {K M : Nat}
    {P : MachineState → α → Nat → Nat → Prop} {Q : MachineState → β → Nat → Nat → Prop}
    (h : AmtS s i K P) (hK : K ≤ M)
    (h' : ∀ t a k m, k ≤ K → P t a k m → AmtS t (j a) (M - k) fun u b k' m' => Q u b (k + k') (m + m')) :
    AmtS s (i >>= j) M Q := by
  refine (SafeSimRun0.bind_var (m₂ := fun _ _ c₁ => M - c₁.steps)
    (P₂ := fun _ a c₁ u b c₂ => (∃ k ≤ K, c₁.steps ≤ k ∧
      ∃ k' ≤ M - k, c₂.steps ≤ k' ∧ Q u b (k + k') (c₁.blocks + c₂.blocks)) ∧ Out (j a) b)
    h hK (fun _ _ c₁ _ hst => by omega) ?_).conseq le_rfl ?_
  · rintro t a c₁ ⟨⟨k, k0, k1, hp⟩, _⟩ _
    exact (h' t a k c₁.blocks k0 hp).conseq (by omega) fun u b c₂ ⟨k', l0, l1, hq⟩ _ =>
      ⟨k, k0, k1, k', l0, l1, hq⟩
  · rintro u b c ⟨_, _, c₁, c₂, ⟨_, ho₁⟩, _, ⟨⟨k, k0, k1, k', l0, l1, hq⟩, ho₂⟩, _, rfl⟩ _
    exact ⟨⟨k + k', by omega, by simp only [ExecCost.add]; omega, hq⟩, ho₁.bind ho₂⟩

theorem AmtS.inv {i : OracleComp HashSpec α} {K : Nat} {Q : MachineState → α → Nat → Nat → Prop}
    {P : α → Prop} (h : AmtS s i K Q) (hP : PathInv P i) :
    AmtS s i K fun t a k m => Q t a k m ∧ P a :=
  (SafeSimRun.inv h hP).conseq le_rfl fun _ _ _ ⟨⟨k, h0, h1, h3⟩, p⟩ _ => ⟨k, h0, h1, h3, p⟩

/-- A `SafeSimRun` with a fixed step bound and block count is an `AmtS`. -/
theorem AmtS.of_run {i : OracleComp HashSpec α} {K k1 n : Nat} {P : MachineState → α → ExecCost → Prop}
    {Q : MachineState → α → Nat → Nat → Prop}
    (h : SafeSimRun s54KgImage s i K P) (hk : K ≤ k1)
    (hQ : ∀ t a c, P t a c → c.steps ≤ K → c.blocks = n ∧ Q t a k1 n) : AmtS s i k1 Q :=
  h.conseq hk fun t a c hp hs => by
    obtain ⟨h1, h2⟩ := hQ t a c hp hs
    exact ⟨k1, le_rfl, by omega, h1 ▸ h2⟩

/-! ### The environment of the search -/

abbrev MB : Word := S54_PC_ms_search

/-- What stays the same during the whole search. -/
structure SEnv (nds : List (List Node)) (s : MachineState) : Prop where
  sp : s.getReg .x2 = BitVec.ofNat 64 S54_SP_F
  gp : s.getReg .x3 = 0x1000#64
  s2 : s.getReg .x18 = 24#64
  s3 : s.getReg .x19 = 0x50000#64
  s4 : s.getReg .x20 = 412#64
  s5 : s.getReg .x21 = 5#64
  s6 : s.getReg .x22 = 0x110000#64
  s7 : s.getReg .x23 = 206#64
  tab : S54MsTabAt s 0xfffd30#64
  stg : TipStaged128 s nds
  z8 : s.getMem 0x1008#64 = 0#64
  z48 : s.getMem 0x1030#64 = 0#64
  z56 : s.getMem 0x1038#64 = 0#64

abbrev envRegs : List Reg := [.x2, .x3, .x18, .x19, .x20, .x21, .x22, .x23]

theorem SEnv.keep {nds : List (List Node)} (h : SEnv nds s)
    (hr : ∀ r ∈ envRegs, t.getReg r = s.getReg r) (hm : ∀ a, t.getMem a = s.getMem a) : SEnv nds t :=
  ⟨(hr _ (by decide)).trans h.sp, (hr _ (by decide)).trans h.gp, (hr _ (by decide)).trans h.s2,
   (hr _ (by decide)).trans h.s3, (hr _ (by decide)).trans h.s4, (hr _ (by decide)).trans h.s5,
   (hr _ (by decide)).trans h.s6, (hr _ (by decide)).trans h.s7,
   fun i hi => (hm _).trans (h.tab i hi),
   TipStaged128.frame h.stg fun a _ _ _ => hm _,
   (hm _).trans h.z8, (hm _).trans h.z48, (hm _).trans h.z56⟩

theorem SEnv.keepC {nds : List (List Node)} {cl : List Reg} (h : SEnv nds s)
    (hr : RegsPreserved cl s t) (hcl : ∀ r ∈ envRegs, r ∉ cl := by decide)
    (hm : ∀ a, t.getMem a = s.getMem a) : SEnv nds t :=
  h.keep (fun r hr' => hr r (hcl r hr')) hm

/-- Row word `k` of node `i`. -/
theorem rowW54 {nds : List (List Node)} (h : SEnv nds s) {i k : Nat} (h1 : 1 ≤ i) (hi : i < 824)
    (hk : k < 8) :
    s.getMem (BitVec.ofNat 64 ((s54T nds).row i + 8 * k)) = s54W i.log2 k := by
  have hl : i.log2 < 10 := (Nat.log2_lt (by omega)).mpr (by omega)
  have e := h.tab (8 * i.log2 + k) (by omega)
  rw [show (0xfffd30#64 : Word) + BitVec.ofNat 64 (8 * (8 * i.log2 + k)) =
      BitVec.ofNat 64 ((s54T nds).row i + 8 * k) by
    rw [show (0xfffd30#64 : Word) = BitVec.ofNat 64 0xfffd30 from rfl, bv_ofNat_add]
    unfold Tab.row; congr 1; simp only [s54T, KG_SP69]; omega] at e
  rw [e]; unfold s54W; congr 1

theorem row_ok {nds : List (List Node)} {i k : Nat} (h1 : 1 ≤ i) (hi : i < 824) (hk : k < 8) :
    safeAccessValid (BitVec.ofNat 64 ((s54T nds).row i + 8 * k)) 8 = true := by
  have hl : i.log2 < 10 := (Nat.log2_lt (by omega)).mpr (by omega)
  apply ok_hi
  · unfold Tab.row; simp only [s54T, KG_SP69]; omega
  · unfold Tab.row; simp only [s54T, KG_SP69, VM_HI]; omega
  · unfold Tab.row; simp only [s54T, KG_SP69, MEMORY_BYTES]; omega

/-! ### m1 blocks -/

shrincs_block m1a := symRun {} ((CODE_ms_search.drop 11).take 4) 0x1000#64 9

theorem ask_blk {nds : List (List Node)} (hpc : s.pc = ad MB 11) (hE : SEnv nds s) {i n : Nat}
    (h1 : 1 ≤ i) (hi : i < 824) (hA : AtN (s54T nds) s i)
    (hn : s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n) :
    ∃ t, SafeSteps s54KgImage s 4 4 t ∧ t.pc = ad MB (if 412 ≤ i then 30 else 15) ∧ SEnv nds t ∧
      AtS (s54T nds) t i n ∧ RegsPreserved [.x5, .x24, .x25] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e5 : s.getReg .x22 + s.getReg .x8 <<< ((5#64 : Word).toNat % 64) = BitVec.ofNat 64 (Tab.sa i) := by
    rw [hE.s6, hA.1]
    change _ + BitVec.ofNat 64 i <<< (5 : Nat) = _
    rw [bv_shl_ofNat_eq i 5 (by decide) (by omega), show (0x110000#64 : Word) = BitVec.ofNat 64 0x110000 from rfl,
      bv_ofNat_add]; unfold Tab.sa; congr 1; omega
  have a := symRun_safe_reloc m1a rfl (CodeAt.sub codeAt_ms_search 11 4 (by decide)) s hpc (by
    simp only [Result.obligsSafe, m1a.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, e5,
      BitVec.add_zero]
    exact ok_lo (by unfold Tab.sa; omega) (by unfold Tab.sa VM_LO; omega))
  have r := SymState.regsPreserved (st := m1a.res.st) (clob := [.x5, .x24, .x25]) rfl s
    (m1a.res.pc.eval s + (MB + BitVec.ofNat 64 (4 * 11) - 0x1000#64))
  have m := SymState.memEq_of_nil (st := m1a.res.st) rfl s
    (m1a.res.pc.eval s + (MB + BitVec.ofNat 64 (4 * 11) - 0x1000#64))
  refine ⟨_, a, ?_, hE.keepC r (hm := m), ⟨⟨(r _ (by decide)).trans hA.1, (r _ (by decide)).trans hA.2⟩, ?_, ?_⟩, r, m⟩
  · rw [SymState.toState_pc]
    dsimp only [m1a.res, E.eval, CmpOp.eval]
    refine pcT ?_ rfl rfl
    rw [hE.s4, hA.1, cV, tn (by unfold MEMORY_BYTES; omega), tn (by unfold MEMORY_BYTES; omega)]; omega
  · simp only [SymState.toState_getReg, m1a.res, RegFile.get, E.eval, BinOp.eval, e5]
  · simp only [SymState.toState_getReg, m1a.res, RegFile.get, E.eval, BinOp.eval, e5, hn]


/-! ### Corrected contract -/

/-- Same values as in `S54KgTop` (duplicated: the search files must not import it). -/
abbrev KG_SR_STEPS : Nat := 1000000000
abbrev KG_SR_BL : Nat := 2000000

/-- `S54MsSpec` with the two missing entry facts `[0x1030] = [0x1038] = 0`. -/
def S54MsSpec2 : Prop :=
  ∀ (seed : BitVec 128) (lv : List (List Node) × Active) (s : MachineState),
    Out (htLeavesM seed 3 0 none) lv →
    s.pc = S54_PC_ms_search → s.getReg .x2 = 0xfffd30#64 → s.getReg .x3 = 0x1000#64 →
    S54MsTabAt s 0xfffd30#64 → TipStaged128 s lv.1 → s.getMem 0x1008#64 = 0#64 →
    s.getMem 0x1030#64 = 0#64 → s.getMem 0x1038#64 = 0#64 →
    (∀ a : Word, 0x50000 ≤ a.toNat → a.toNat < 0x70000 → s.getMem a = 0#64) →
    (∀ a : Word, 0x7ce00 ≤ a.toNat → a.toNat < 0xfffcb8 → s.getMem a = 0#64) →
    SafeSimRun s54KgImage s (searchP (htCtx 3 0 lv.1) (htShape 3) (htHeight 3)) KG_SR_STEPS
      (fun t top c =>
        t.pc = S54_PC_kg_finish ∧ t.getReg .x3 = 0x1000#64 ∧
        t.getReg .x19 = 0x50000#64 ∧ t.getReg .x21 = 5#64 ∧
        t.getMem 0x1008#64 = 0#64 ∧ t.getMem 0x1030#64 = 0#64 ∧ t.getMem 0x1038#64 = 0#64 ∧
        t.getMem 0x50040#64 = nodeLo0 ((top.map nodesOf).getD (0, 0)).1 ∧
        t.getMem 0x50048#64 = nodeLo1 ((top.map nodesOf).getD (0, 0)).1 ∧
        t.getMem 0x50060#64 = nodeLo0 ((top.map nodesOf).getD (0, 0)).2 ∧
        t.getMem 0x50068#64 = nodeLo1 ((top.map nodesOf).getD (0, 0)).2 ∧
        nodeHiBit ((top.map nodesOf).getD (0, 0)).1 = 0 ∧
        nodeHiBit ((top.map nodesOf).getD (0, 0)).2 = 0 ∧
        c.blocks ≤ KG_SR_BL)

theorem node_zero : nodeLo0 (0 : Node) = 0#64 ∧ nodeLo1 (0 : Node) = 0#64 ∧ nodeHiBit (0 : Node) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ### Interfaces of the two phases (proved in `S54KgSearchA`/`B`, used in `C`) -/

/-- **Lazy phase** at the root: from `m1_look` (ms 17) to `m2_start` (ms 79, no pair) or `m1_found`
(ms 36, the pair in a0/a1). -/
def S54LazyTop (cL c0 : Nat) : Prop :=
  ∀ (nds : List (List Node)) (c : Ctx) (β n : Nat) (tl tr : Tr) (k : Nat) (s : MachineState),
    Fits (s54T nds) c (.join β n tl tr) 1 k 0 → SEnv nds s → s.pc = ad MB 17 →
    s.getReg .x8 = 1#64 → s.getReg .x9 = BitVec.ofNat 64 KG_SP69 → s.getReg .x24 = BitVec.ofNat 64 (Tab.sa 1) →
    S54LazyAt (s54T nds) s (.join β n tl tr) 1 0 (.join [] (PSt.init tl) (PSt.init tr) 0 []) →
    AmtS s (fillP β (nextP c tl (k - 1) 0) (nextP c tr (k - 1) 1) (tl.cap + tr.cap) ⟨PSt.init tl, PSt.init tr, 0, []⟩)
      (cL * (tl.hardAt + tr.hardAt) + c0) fun u y κ m =>
        SEnv nds u ∧ RegsPreserved allClob s u ∧ MemEqOutside (S54Wr (s54T nds)) s u ∧ S54Chg (s54T nds) (Sub 1) s u ∧
        S54LazyAt (s54T nds) u (.join β n tl tr) 1 0 (.join [] y.2.l y.2.r y.2.s y.2.q) ∧
        y.2.l.es.length = (y.2.s + 1) / 2 ∧ y.2.r.es.length = y.2.s / 2 ∧ Even tl y.2.l ∧ Even tr y.2.r ∧
        m = tot y.2.l + tot y.2.r ∧ κ ≤ cL * m + c0 ∧
        match y.2.q with
        | [] => u.pc = ad MB 79
        | p :: _ => u.pc = ad MB 36 ∧ u.getReg .x9 = BitVec.ofNat 64 KG_SP69 ∧
            u.getReg .x10 = BitVec.ofNat 64 p.1 ∧ u.getReg .x11 = BitVec.ofNat 64 p.2


/-- `S54Chg` that also lets the nonce words of the tip staging (`ms_htip`) change. -/
def S54ChgL (T : Tab) (S : Nat → Prop) (s t : MachineState) : Prop :=
  ∀ a < MEMORY_BYTES, ¬ Scr T a →
    ¬ (0x70000 ≤ a ∧ a < 0x7ce00 ∧ a % 128 < 8) →
    (∀ j, 1 ≤ j → j < 2 * T.tip0 → S j → ¬ S54Own T j a) →
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)

/-- `S54LazyTop` with `Signer.Plain c` and the nonce words allowed to change (`S54ChgL`). This is the
lazy interface actually used by the top theorem. -/
def S54LazyTop' (cL c0 : Nat) : Prop :=
  ∀ (nds : List (List Node)) (c : Ctx) (β n : Nat) (tl tr : Tr) (k : Nat) (s : MachineState),
    Signer.Plain c → Fits (s54T nds) c (.join β n tl tr) 1 k 0 → SEnv nds s → s.pc = ad MB 17 →
    s.getReg .x8 = 1#64 → s.getReg .x9 = BitVec.ofNat 64 KG_SP69 → s.getReg .x24 = BitVec.ofNat 64 (Tab.sa 1) →
    S54LazyAt (s54T nds) s (.join β n tl tr) 1 0 (.join [] (PSt.init tl) (PSt.init tr) 0 []) →
    AmtS s (fillP β (nextP c tl (k - 1) 0) (nextP c tr (k - 1) 1) (tl.cap + tr.cap) ⟨PSt.init tl, PSt.init tr, 0, []⟩)
      (cL * (tl.hardAt + tr.hardAt) + c0) fun u y κ m =>
        SEnv nds u ∧ RegsPreserved allClob s u ∧ MemEqOutside (S54Wr (s54T nds)) s u ∧ S54ChgL (s54T nds) (Sub 1) s u ∧
        S54LazyAt (s54T nds) u (.join β n tl tr) 1 0 (.join [] y.2.l y.2.r y.2.s y.2.q) ∧
        y.2.l.es.length = (y.2.s + 1) / 2 ∧ y.2.r.es.length = y.2.s / 2 ∧ Even tl y.2.l ∧ Even tr y.2.r ∧
        m = tot y.2.l + tot y.2.r ∧ κ ≤ cL * m + c0 ∧
        match y.2.q with
        | [] => u.pc = ad MB 79
        | p :: _ => u.pc = ad MB 36 ∧ u.getReg .x9 = BitVec.ofNat 64 KG_SP69 ∧
            u.getReg .x10 = BitVec.ofNat 64 p.1 ∧ u.getReg .x11 = BitVec.ofNat 64 p.2

/-- **Second phase** of the subtree at node `i ≥ 2`: from the descent loop head (ms 81) with the program
at `i`, to `m2_up` (ms 249) with the program at `i` again. -/
def S54BatchTop (W : Tr → Nat → Nat) (cL : Nat) : Prop :=
  ∀ (nds : List (List Node)) (c : Ctx) (t : Tr) (i k x : Nat) (st : PSt) (s : MachineState),
    2 ≤ i → Fits (s54T nds) c t i k x → SEnv nds s → s.pc = ad MB 81 → AtN (s54T nds) s i → MarkZ s →
    S54LazyAt (s54T nds) s t i st.es.length st → Even t st → Pd t st →
    AmtS s (batchP c t k x st) (W t i - cL * tot st) fun u y κ m =>
      SEnv nds u ∧ RegsPreserved allClob s u ∧ MemEqOutside (S54Wr (s54T nds)) s u ∧
      S54ChgB (s54T nds) (Sub i) s u ∧ u.pc = ad MB 249 ∧ AtN (s54T nds) u i ∧ MarkZ u ∧
      EntT (s54T nds) u i y.1 ∧ S54UseB (s54T nds) u i y.1.es y.2.2 ∧ y.2.2.Nodup ∧
      (∀ j ∈ y.2.2, j < y.1.es.length) ∧ y.2.1 ≤ y.1.es.length ∧
      m + tot st ≤ t.hardAt ∧ κ + cL * tot st ≤ W t i

/-- The budget the top theorem needs from the two phases (concrete shape of tree 3). -/
def S54BudgetOK (cL c0 : Nat) (W : Tr → Nat → Nat) : Prop :=
  ∀ β n tl tr, htShape 3 = .join β n tl tr →
    cL * (tl.hardAt + tr.hardAt) + c0 + W tl 2 + W tr 3 ≤ 900000000 ∧ tl.hardAt + tr.hardAt ≤ 1000000

end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
end

/-! ## Formerly module `ShrincsGolfCandidate.Match.Machine.S54KgSearchB` -/
section
set_option Elab.async false

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolfCandidate.S2769.Top

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

/-! ### Moves between nodes (descent loop ms 81–84, `m2_up` ms 249–256) -/

shrincs_block wD0 := symRun {} ((CODE_ms_search.drop 81).take 1) 0x1000#64 1
shrincs_block wD1 := symRun {} ((CODE_ms_search.drop 82).take 3) 0x1000#64 3
shrincs_block wU := symRun {} ((CODE_ms_search.drop 249).take 3) 0x1000#64 3
shrincs_block wU2 := symRun {} ((CODE_ms_search.drop 252).take 5) 0x1000#64 5

structure SMv (nds : List (List Node)) (n p j : Nat) (s t : MachineState) : Prop where
  run : SafeSteps s54KgImage s n n t
  pc : t.pc = ad MB p
  at_ : AtN (s54T nds) t j
  env : SEnv nds t
  regs : RegsPreserved [.x5, .x8, .x9] s t
  mem : ∀ a, t.getMem a = s.getMem a

theorem log2_kid54 {i e : Nat} (hi : 1 ≤ i) (he : e < 2) : (2 * i + e).log2 = i.log2 + 1 := by
  rw [Nat.log2_def, if_pos (by omega)]; congr 2; omega

theorem mv_tip {nds : List (List Node)} {s : MachineState} {i : Nat} (e : SEnv nds s) (hA : AtN (s54T nds) s i)
    (hi : 412 ≤ i) (hi2 : i < 824) (hpc : s.pc = ad MB 81) : ∃ t, SMv nds 1 85 i s t := by
  have a := symRun_safe_reloc wD0 rfl (CodeAt.sub codeAt_ms_search 81 1 (by decide)) s hpc (by
    simp only [Result.obligsSafe, wD0.res, Oblig.allSafe])
  have r := SymState.regsPreserved (st := wD0.res.st) (clob := []) rfl s
    (wD0.res.pc.eval s + (MB + BitVec.ofNat 64 (4 * 81) - 0x1000#64))
  have m := SymState.memEq_of_nil (st := wD0.res.st) rfl s
    (wD0.res.pc.eval s + (MB + BitVec.ofNat 64 (4 * 81) - 0x1000#64))
  refine ⟨_, ⟨a, ?_, ⟨(r _ (by decide)).trans hA.1, (r _ (by decide)).trans hA.2⟩, e.keepC r (hm := m), fun x _ => r x (by simp), m⟩⟩
  rw [SymState.toState_pc]
  dsimp only [wD0.res, E.eval, CmpOp.eval]
  have := pcT (b := MB) (p := 85) (q := 82) (P := 412 ≤ i) (c := !(s.getReg .x8).ult (s.getReg .x20)) (x := 4112#64) (y := 4100#64) (off := BitVec.ofNat 64 (4 * 81))
    (by rw [e.s4, hA.1, cV, tn (by unfold MEMORY_BYTES; omega), tn (by unfold MEMORY_BYTES; omega)]; constructor <;> intro <;> omega) rfl rfl
  rw [if_pos (show 412 ≤ i from hi)] at this
  exact this

theorem mv_down {nds : List (List Node)} {s : MachineState} {i : Nat} (e : SEnv nds s) (hA : AtN (s54T nds) s i)
    (h1 : 1 ≤ i) (hi : i < 412) (hpc : s.pc = ad MB 81) : ∃ t, SMv nds 4 81 (2 * i) s t := by
  have a := symRun_safe_reloc wD0 rfl (CodeAt.sub codeAt_ms_search 81 1 (by decide)) s hpc (by
    simp only [Result.obligsSafe, wD0.res, Oblig.allSafe])
  have r := SymState.regsPreserved (st := wD0.res.st) (clob := []) rfl s
    (wD0.res.pc.eval s + (MB + BitVec.ofNat 64 (4 * 81) - 0x1000#64))
  have m := SymState.memEq_of_nil (st := wD0.res.st) rfl s
    (wD0.res.pc.eval s + (MB + BitVec.ofNat 64 (4 * 81) - 0x1000#64))
  set t := wD0.res.st.toState s (wD0.res.pc.eval s + (MB + BitVec.ofNat 64 (4 * 81) - 0x1000#64))
  have tp : t.pc = ad MB 82 := by
    rw [SymState.toState_pc]
    dsimp only [wD0.res, E.eval, CmpOp.eval]
    have := pcT (b := MB) (p := 85) (q := 82) (P := 412 ≤ i) (c := !(s.getReg .x8).ult (s.getReg .x20)) (x := 4112#64) (y := 4100#64) (off := BitVec.ofNat 64 (4 * 81))
      (by rw [e.s4, hA.1, cV, tn (by unfold MEMORY_BYTES; omega), tn (by unfold MEMORY_BYTES; omega)]; constructor <;> intro <;> omega) rfl rfl
    rw [if_neg (show ¬ 412 ≤ i by omega)] at this
    exact this
  have a2 := symRun_safe_reloc wD1 rfl (CodeAt.sub codeAt_ms_search 82 3 (by decide)) t tp (by
    simp only [Result.obligsSafe, wD1.res, Oblig.allSafe])
  have r2 := SymState.regsPreserved (st := wD1.res.st) (clob := [.x8, .x9]) rfl t
    (wD1.res.pc.eval t + (MB + BitVec.ofNat 64 (4 * 82) - 0x1000#64))
  have m2 := SymState.memEq_of_nil (st := wD1.res.st) rfl t
    (wD1.res.pc.eval t + (MB + BitVec.ofNat 64 (4 * 82) - 0x1000#64))
  have rt : ∀ x, t.getReg x = s.getReg x := fun x => r x (by simp)
  have mm : ∀ a, (wD1.res.st.toState t (wD1.res.pc.eval t + (MB + BitVec.ofNat 64 (4 * 82) - 0x1000#64))).getMem a = s.getMem a :=
    fun a => (m2 a).trans (m a)
  have rr : RegsPreserved [.x5, .x8, .x9] s (wD1.res.st.toState t (wD1.res.pc.eval t + (MB + BitVec.ofNat 64 (4 * 82) - 0x1000#64))) :=
    fun x hx => (r2 x (by revert hx; simp)).trans (rt x)
  refine ⟨_, ⟨a.trans a2, ?_, ⟨?_, ?_⟩, e.keepC rr (hm := mm), rr, mm⟩⟩
  · rw [SymState.toState_pc]; dsimp only [wD1.res, E.eval]
    exact bv_reloc_off _ _ _ _ (by decide)
  · simp only [SymState.toState_getReg, wD1.res, RegFile.get, E.eval, BinOp.eval, rt, hA.1]
    rw [show ((1#64 : Word).toNat % 64) = 1 from rfl, bv_shl_ofNat_eq i 1 (by decide) (by omega)]; congr 1; ring
  · simp only [SymState.toState_getReg, wD1.res, RegFile.get, E.eval, BinOp.eval, rt, hA.2]
    rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, ad8, Tab.row, Tab.row, show (2 * i).log2 = i.log2 + 1 from log2_kid54 (e := 0) h1 (by omega)]
    congr 1

theorem and1_even (i : Nat) (hi : 2 * i < 2 ^ 64) : BitVec.ofNat 64 (2 * i) &&& 1#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt hi, show (1#64 : Word).toNat = 1 from rfl, Nat.and_one_is_mod]; simp

theorem and1_odd (i : Nat) (hi : 2 * i + 1 < 2 ^ 64) : ¬ BitVec.ofNat 64 (2 * i + 1) &&& 1#64 = 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt hi, show (1#64 : Word).toNat = 1 from rfl, Nat.and_one_is_mod,
    show (0#64 : Word).toNat = 0 from rfl] at this
  omega

theorem mv_right {nds : List (List Node)} {s : MachineState} {i : Nat} (e : SEnv nds s) (hA : AtN (s54T nds) s (2 * i))
    (h1 : 1 ≤ i) (hi : i < 412) (hpc : s.pc = ad MB 249) : ∃ t, SMv nds 3 81 (2 * i + 1) s t := by
  have a := symRun_safe_reloc wU rfl (CodeAt.sub codeAt_ms_search 249 3 (by decide)) s hpc (by
    simp only [Result.obligsSafe, wU.res, Oblig.allSafe])
  have r := SymState.regsPreserved (st := wU.res.st) (clob := [.x5, .x8]) rfl s
    (wU.res.pc.eval s + (MB + BitVec.ofNat 64 (4 * 249) - 0x1000#64))
  have m := SymState.memEq_of_nil (st := wU.res.st) rfl s
    (wU.res.pc.eval s + (MB + BitVec.ofNat 64 (4 * 249) - 0x1000#64))
  refine ⟨_, ⟨a, ?_, ⟨?_, ?_⟩, e.keepC r (hm := m), fun x hx => r x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto), m⟩⟩
  · rw [SymState.toState_pc]
    dsimp only [wU.res, E.eval, CmpOp.eval, BinOp.eval]
    show _ = ad MB (if True then 81 else 252)
    refine pcT ?_ rfl rfl
    rw [cE, hA.1, and1_even i (by omega)]; simp
  · simp only [SymState.toState_getReg, wU.res, RegFile.get, E.eval, BinOp.eval, hA.1]
    exact ad8 _ 1
  · rw [r _ (by decide), hA.2, Tab.row, Tab.row, log2_kid54 (e := 1) h1 (by omega),
      show (2 * i).log2 = i.log2 + 1 from log2_kid54 (e := 0) h1 (by omega)]

theorem wk_sub_one54 (n : Nat) : BitVec.ofNat 64 (n + 1) + 18446744073709551615#64 = BitVec.ofNat 64 n := by
  rw [show (18446744073709551615#64 : Word) = -BitVec.ofNat 64 1 by decide +kernel, ← ad8, add_neg_cancel_right]
theorem wk_sub_row54 (n : Nat) : BitVec.ofNat 64 (n + 64) + 18446744073709551552#64 = BitVec.ofNat 64 n := by
  rw [show (18446744073709551552#64 : Word) = -BitVec.ofNat 64 64 by decide +kernel, ← ad8, add_neg_cancel_right]

/-- `m2_up` at a right child: to the join `i` (ms 100), or to `m2_root` (ms 257) at the root. -/
theorem mv_up {nds : List (List Node)} {s : MachineState} {i : Nat} (e : SEnv nds s) (hA : AtN (s54T nds) s (2 * i + 1))
    (h1 : 1 ≤ i) (hi : i < 412) (hpc : s.pc = ad MB 249) : ∃ t, SMv nds 8 (if i = 1 then 257 else 100) i s t := by
  have a := symRun_safe_reloc wU rfl (CodeAt.sub codeAt_ms_search 249 3 (by decide)) s hpc (by
    simp only [Result.obligsSafe, wU.res, Oblig.allSafe])
  have r := SymState.regsPreserved (st := wU.res.st) (clob := [.x5, .x8]) rfl s
    (wU.res.pc.eval s + (MB + BitVec.ofNat 64 (4 * 249) - 0x1000#64))
  have m := SymState.memEq_of_nil (st := wU.res.st) rfl s
    (wU.res.pc.eval s + (MB + BitVec.ofNat 64 (4 * 249) - 0x1000#64))
  set t := wU.res.st.toState s (wU.res.pc.eval s + (MB + BitVec.ofNat 64 (4 * 249) - 0x1000#64))
  have tp : t.pc = ad MB 252 := by
    rw [SymState.toState_pc]
    dsimp only [wU.res, E.eval, CmpOp.eval, BinOp.eval]
    show _ = ad MB (if False then 81 else 252)
    refine pcT ?_ rfl rfl
    rw [cE, hA.1]; simpa using and1_odd i (by omega)
  have t8 : t.getReg .x8 = BitVec.ofNat 64 (2 * i + 1 + 1) := by
    simp only [t, SymState.toState_getReg, wU.res, RegFile.get, E.eval, BinOp.eval, hA.1]
    exact ad8 _ 1
  have a2 := symRun_safe_reloc wU2 rfl (CodeAt.sub codeAt_ms_search 252 5 (by decide)) t tp (by
    simp only [Result.obligsSafe, wU2.res, Oblig.allSafe])
  have r2 := SymState.regsPreserved (st := wU2.res.st) (clob := [.x5, .x8, .x9]) rfl t
    (wU2.res.pc.eval t + (MB + BitVec.ofNat 64 (4 * 252) - 0x1000#64))
  have m2 := SymState.memEq_of_nil (st := wU2.res.st) rfl t
    (wU2.res.pc.eval t + (MB + BitVec.ofNat 64 (4 * 252) - 0x1000#64))
  have hv : (t.getReg .x8 + 18446744073709551615#64) >>> 1 = BitVec.ofNat 64 i := by
    rw [t8, wk_sub_one54]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow]; omega
  have mm : ∀ a, (wU2.res.st.toState t (wU2.res.pc.eval t + (MB + BitVec.ofNat 64 (4 * 252) - 0x1000#64))).getMem a = s.getMem a :=
    fun a => (m2 a).trans (m a)
  have rr : RegsPreserved [.x5, .x8, .x9] s (wU2.res.st.toState t (wU2.res.pc.eval t + (MB + BitVec.ofNat 64 (4 * 252) - 0x1000#64))) :=
    fun x hx => (r2 x hx).trans (r x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto))
  refine ⟨_, ⟨a.trans a2, ?_, ⟨?_, ?_⟩, e.keepC rr (hm := mm), rr, mm⟩⟩
  · rw [SymState.toState_pc]
    dsimp only [wU2.res, E.eval, CmpOp.eval]
    refine pcF ?_ rfl rfl
    have hv' : (t.getReg .x8 + 18446744073709551615#64) >>> ((1#64 : Word).toNat % 64) = BitVec.ofNat 64 i := hv
    simp only [BinOp.eval, hv', cN]
    constructor
    · intro h h'; exact h (by rw [h'])
    · intro h h'; apply h
      have := congrArg BitVec.toNat h'
      rwa [bv_ofNat_toNat_of_lt (by omega)] at this
  · simp only [SymState.toState_getReg, wU2.res, RegFile.get, E.eval, BinOp.eval]
    exact hv
  · simp only [SymState.toState_getReg, wU2.res, RegFile.get, E.eval, BinOp.eval]
    rw [r _ (by decide), hA.2, Tab.row, Tab.row, log2_kid54 (e := 1) h1 (by omega),
      show (s54T nds).tb + 64 * (i.log2 + 1) = (s54T nds).tb + 64 * i.log2 + 64 by ring, wk_sub_row54]

/-! ### What the second phase may change -/

/-- `S54ChgB` that also lets the nonce words of the tip staging (`ms_htip`) change. -/
def S54ChgN (T : Tab) (S : Nat → Prop) (s t : MachineState) : Prop :=
  ∀ a < MEMORY_BYTES, ¬ Scr T a →
    ¬ (0x118000 ≤ a ∧ a < 0x190000 ∨ 0x58c000 ≤ a ∧ a < 0x5b8000) →
    ¬ (0x70000 ≤ a ∧ a < 0x7ce00 ∧ a % 128 < 8) →
    (∀ j, 1 ≤ j → j < 2 * T.tip0 → S j → ¬ S54Own T j a) →
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)

theorem s54_own_wrk (nds : List (List Node)) {j a : Nat} (hj : j < 824) (h : S54Own (s54T nds) j a) :
    ¬ (0x118000 ≤ a ∧ a < 0x190000 ∨ 0x58c000 ≤ a ∧ a < 0x5b8000) ∧ ¬ (0x70000 ≤ a ∧ a < 0x7ce00 ∧ a % 128 < 8) := by
  rcases h with h | ⟨nd, h1 | h1 | h1⟩
  · simp only [Tab.sa] at h; omega
  · have := s54_eb_ok nds nd; simp only [S54_ENT_HI] at *; omega
  · have := s54_lb_ok nds nd; simp only [S54_TAB_LO, S54_TAB_HI] at *; omega
  · have := s54_ub_ok nds nd; simp only [S54_TAB_LO, S54_TAB_HI] at *; omega

theorem chg_own54 {nds : List (List Node)} {S : Nat → Prop} {s u : MachineState} (h : S54ChgN (s54T nds) S s u) {j : Nat}
    (h1 : 1 ≤ j) (h2 : j < 824) (hS : ¬ S j) (a : Nat) (ha : S54Own (s54T nds) j a) :
    u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
  obtain ⟨n1, n2⟩ := s54Own_scr nds h2 ha
  obtain ⟨w1, w2⟩ := s54_own_wrk nds h2 ha
  exact h a n2 n1 w1 w2 fun k k1 k2 k3 hk => hS (s54T_sep nds k j a k1 k2 h1 h2 hk ha ▸ k3)

theorem S54ChgN.trans' {T : Tab} {S S' R : Nat → Prop} {s t u : MachineState} (h : S54ChgN T S s t) (h' : S54ChgN T S' t u)
    (h1 : ∀ j, S j → R j) (h2 : ∀ j, S' j → R j) : S54ChgN T R s u := fun a a1 a2 a3 a4 a5 =>
  (h' a a1 a2 a3 a4 fun j j1 j2 j3 => a5 j j1 j2 (h2 j j3)).trans (h a a1 a2 a3 a4 fun j j1 j2 j3 => a5 j j1 j2 (h1 j j3))

/-! ### The statements for one node -/

/-- After the second phase at node `i`. -/
structure S54PostB (nds : List (List Node)) (i : Nat) (S : Nat → Prop) (s u : MachineState) (rd : Nat) (es : List PEnt)
    (nF : Nat) (us : List Nat) : Prop where
  env : SEnv nds u
  regs : RegsPreserved allClob s u
  mem : MemEqOutside (S54Wr (s54T nds)) s u
  chg : S54ChgN (s54T nds) S s u
  pc : u.pc = ad MB 249
  at_ : AtN (s54T nds) u i
  mark : MarkZ u
  node : S54NodeD (s54T nds) u i rd es nF us

/-- Steps for an entry (ask or nonce) and for a half-step of the reads. -/
abbrev cE54 : Nat := 300
abbrev cH54 : Nat := 200
/-- Buckets that `m2_lists` clears at node `i`. -/
def zw54 (i : Nat) : Nat := if i % 2 = 0 then 1 else s54Mod i
/-- `m2_lists`: `ms_twins` on `m` entries, `u` used entries, `z` buckets. -/
def tail54 (m u z : Nat) : Nat := Nat.clog 2 m * (16 * m + 21) + 36 * m + 60 * u + 3 * z + 200
def wTip54 (z : Nat) : Nat := tail54 5 5 z + 100
def wJoin54 (n a z : Nat) : Nat := 200 * a + 100 * n + tail54 (2 * n) n z + 300

/-- **A nonce node** (ms 85). -/
def S54TipStmt : Prop :=
  ∀ (nds : List (List Node)) (c : Ctx) (i k x : Nat) (es : List PEnt) (s : MachineState), Signer.Plain c →
    SEnv nds s → (s54T nds).Nd i → Fits (s54T nds) c (.tip 5) i k x → s.pc = ad MB 85 → AtN (s54T nds) s i → MarkZ s →
    S54NodeL (s54T nds) s i es.length es → es.length ≤ 5 →
    AmtS s (tipsP c k x (5 - es.length) es) (cE54 * (5 - es.length) + wTip54 (zw54 i)) fun u es' _ m =>
      m = 5 - es.length ∧ es'.length = 5 ∧
      S54PostB nds i (fun j => j = i) s u es.length es' 5 (loneP es' (List.range es'.length))

/-- **A join below the root** (ms 100) when both children are done. -/
def S54JoinStmt : Prop :=
  ∀ (nds : List (List Node)) (c : Ctx) (i k x a : Nat) (l r : PSt) (nl nr : Nat) (ul ur : List Nat) (es : List PEnt) (st : Nat)
    (q : List (Nat × Nat)) (s : MachineState), Signer.Plain c →
    SEnv nds s → (s54T nds).Nd i → i < 412 → IsAsk (c.ask k x 0) ((s54T nds).hdJ i) (s54T nds).x2 → s.pc = ad MB 100 →
    AtN (s54T nds) s i → MarkZ s →
    S54NodeL (s54T nds) s i es.length es → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st →
    WaitAt (s54T nds) s i st q → MoreI ((s54T nds).cap i) nl nr es st q →
    S54NodeD (s54T nds) s (2 * i) (min ((st + 1) / 2) nl) l.es nl ul →
    S54NodeD (s54T nds) s (2 * i + 1) (min (st / 2) nr) r.es nr ur →
    nl ≤ a → nr ≤ a → l.es.length ≤ 2 * a → ul.length ≤ a → st < 2 ^ 64 →
    AmtS s (nodeP c ((s54T nds).bt (2 * i)) ((s54T nds).cap i) k x l r nl nr ul ur es st q)
      (cE54 * (2 * (s54T nds).cap i - es.length) + cH54 * (nl + nr - st) + wJoin54 ((s54T nds).cap i) a (zw54 i))
      fun u y _ m =>
        S54PostB nds i (fun j => j = i ∨ j = 2 * i ∨ j = 2 * i + 1) s u es.length y.1 y.2.1 y.2.2 ∧
        EntsAt u ((s54T nds).eb (2 * i)) l.es ∧ EntsAt u ((s54T nds).eb (2 * i + 1)) r.es ∧
        es.length ≤ y.2.1 ∧ y.2.1 ≤ (s54T nds).cap i ∧ y.2.2.length ≤ (s54T nds).cap i ∧
        y.1.length = es.length + m ∧ y.1.length ≤ 2 * (s54T nds).cap i

/-! ### The walk over the subtree (`BatchTop` from the two node statements) -/

def cr54 (st : PSt) : Nat := cE54 * tot st + cH54 * Wk.hs st

def wW54 : Tr → Nat → Nat
  | .tip r, i => cE54 * r + wTip54 (zw54 i) + 1
  | .join _ n l r, i => cE54 * (2 * n) + cH54 * (2 * l.cap) + wJoin54 n l.cap (zw54 i) + 15 + wW54 l (2 * i) + wW54 r (2 * i + 1)

theorem cr_le54 {nds : List (List Node)} {c : Ctx} : ∀ {t : Tr} {st : PSt} {i k x : Nat}, Fits (s54T nds) c t i k x → Even t st →
    st.es.length ≤ t.cap ∧ cr54 st + 1 ≤ wW54 t i ∧ tot st ≤ t.hardAt
  | .tip r, .tip es, i, k, x, _, e => by
    have e : es.length ≤ r := e
    refine ⟨e, ?_, e⟩
    simp only [cr54, tot, Wk.hs, wW54, cE54, cH54]; omega
  | .join _ n l r, .join es a b' s q, i, k, x, f, e => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := e
    obtain ⟨-, -, -, -, f5, f6, f7⟩ := f
    obtain ⟨a1, a2, a3⟩ := cr_le54 f6 e4
    obtain ⟨b1, b2, b3⟩ := cr_le54 f7 e5
    refine ⟨e1, ?_, ?_⟩
    · simp only [cr54, tot, Wk.hs, wW54, cE54, cH54] at a2 b2 ⊢; omega
    · simp only [tot, Tr.hardAt]; omega
  | .tip _, .join .., _, _, _, _, e => e.elim
  | .join .., .tip _, _, _, _, _, e => e.elim

theorem ents_own54 {nds : List (List Node)} {s u : MachineState} {i : Nat} {es : List PEnt} (hi : (s54T nds).Nd i)
    (hr : es.length ≤ (s54T nds).room i)
    (hm : ∀ a, S54Own (s54T nds) i a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a))
    (h : EntsAt s ((s54T nds).eb i) es) : EntsAt u ((s54T nds).eb i) es :=
  Wk.ents_frame (fun _ _ _ _ => hm _ (Or.inr ⟨hi, Or.inl ⟨by omega, by omega⟩⟩)) h

theorem EntN.frame54 {nds : List (List Node)} {s u : MachineState} : ∀ {i : Nat} {st : PSt}, 2 ≤ i →
    (∀ j, Sub i j → j < 824 → ∀ a, S54Own (s54T nds) j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) →
    Wk.EntN (s54T nds) s i st → Wk.EntN (s54T nds) u i st
  | i, .tip _, hi, hm, ⟨h1, h2, h3⟩ => ⟨h1, ents_own54 ⟨hi, h1⟩ h3 (hm i (Sub.reflZ i) h1) h2, h3⟩
  | i, .join .., hi, hm, ⟨h1, ⟨h2, h3⟩, h4, h5⟩ => ⟨h1, ⟨ents_own54 ⟨hi, h1⟩ h3 (hm i (Sub.reflZ i) h1) h2, h3⟩,
      EntN.frame54 (by omega) (fun j hj => hm j (Sub.upZ (e := 0) (by omega) hj)) h4,
      EntN.frame54 (by omega) (fun j hj => hm j (Sub.upZ (e := 1) (by omega) hj)) h5⟩

theorem EntN.kid54 {nds : List (List Node)} {s u : MachineState} {i : Nat} {st : PSt} (hi : 2 ≤ i)
    (h : Wk.EntN (s54T nds) s i st) (he : EntsAt u ((s54T nds).eb i) st.es)
    (hm : ∀ j, 2 * i ≤ j → j < 824 → ∀ a, S54Own (s54T nds) j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) :
    Wk.EntN (s54T nds) u i st := by
  cases st with
  | tip es => exact ⟨h.1, he, h.2.2⟩
  | join es l r a q =>
    exact ⟨h.1, ⟨he, h.2.1.2⟩, EntN.frame54 (by omega) (fun j hj => hm j hj.geZ) h.2.2.1,
      EntN.frame54 (by omega) (fun j hj => hm j (by have := Sub.geZ hj; omega)) h.2.2.2⟩

/-- After the second phase of the subtree `t` at node `i`; `m` calls. -/
structure Post54 (nds : List (List Node)) (t : Tr) (i : Nat) (s : MachineState) (st : PSt) (u : MachineState)
    (y : PSt × Nat × List Nat) (m : Nat) : Prop where
  node : S54PostB nds i (Sub i) s u st.es.length y.1.es y.2.1 y.2.2
  ent : Wk.EntN (s54T nds) u i y.1
  le1 : st.es.length ≤ y.2.1
  le2 : y.2.1 ≤ t.cap
  le3 : y.2.2.length ≤ t.cap
  le4 : y.1.es.length ≤ 2 * t.cap
  hard : m + tot st ≤ t.hardAt

theorem SMv.postB {nds : List (List Node)} {n p j i rd nF : Nat} {S R : Nat → Prop} {s t u : MachineState} {es : List PEnt}
    {us : List Nat} (h : SMv nds n p j s t) (hp : S54PostB nds i S t u rd es nF us) (hS : ∀ j, S j → R j) :
    S54PostB nds i R s u rd es nF us :=
  ⟨hp.env, (h.regs.mono (by decide)).trans hp.regs (fun _ h => h) (fun _ h => h), fun a ha => (hp.mem a ha).trans (h.mem a),
    fun a a1 a2 a3 a4 a5 => (hp.chg a a1 a2 a3 a4 fun j b1 b2 b3 => a5 j b1 b2 (hS j b3)).trans (h.mem _), hp.pc, hp.at_,
    hp.mark, hp.node⟩

theorem walk54 {nds : List (List Node)} {c : Ctx} (plain : Signer.Plain c) (hT : S54TipStmt) (hJ : S54JoinStmt) :
    ∀ (t : Tr) (i k x : Nat) (st : PSt) (s : MachineState),
    SEnv nds s → (s54T nds).Nd i → Fits (s54T nds) c t i k x → s.pc = ad MB 81 → AtN (s54T nds) s i → MarkZ s →
    S54LazyAt (s54T nds) s t i st.es.length st → Even t st → Pd t st →
    AmtS s (batchP c t k x st) (wW54 t i - cr54 st) fun u y _ m => Post54 nds t i s st u y m
  | .tip r, i, k, x, .tip es, s, hE, hi, hF, hpc, hA, hm, hz, he, _ => by
    obtain rfl : r = 5 := hF.2.2.1
    have he' : es.length ≤ 5 := he
    obtain ⟨t, mv⟩ := mv_tip hE hA hF.1 hF.2.1 hpc
    have key := hT nds c i k x es t plain mv.env hi hF mv.pc mv.at_ (Wk.markZ_mem hm mv.mem)
      (S54NodeL.frameZ hi (fun a _ => mv.mem _) hz.1) he'
    have e : wW54 (.tip 5) i - cr54 (.tip es) = 1 + (cE54 * (5 - es.length) + wTip54 (zw54 i)) := by
      simp only [wW54, cr54, tot, Wk.hs, cE54, cH54]; omega
    rw [e, batchP]
    refine AmtS.steps mv.run le_rfl (key.bind le_rfl fun u es' κ m hκ ⟨q1, q2, q3⟩ => AmtS.pure ?_)
    refine ⟨?_, ⟨hF.2.1, q3.node.ents, q3.node.room⟩, ?_, ?_, ?_, ?_, ?_⟩
    · have := mv.postB q3 (R := Sub i) fun j hj => hj ▸ Sub.reflZ i
      rw [← q2] at this
      exact this
    · exact he'.trans_eq q2.symm
    · exact q2.le
    · refine (List.length_filter_le _ _).trans ?_
      rw [List.length_range]; exact q2.le
    · change es'.length ≤ 2 * 5; omega
    · change m + 0 + es.length ≤ 5; omega
  | .join β n tl tr, i, k, x, .join es l r a q, s, hE, hi, hF, hpc, hA, hm, hz, he, hd => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := he
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hF
    obtain ⟨d1, d2, d3⟩ := hd
    obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := hz
    have i2 := hi.1
    obtain ⟨rfl, hask⟩ := g3 (by omega)
    have z1 := z1 (by omega)
    rw [← e2, min_self] at z6
    rw [← e3, min_self] at z7
    have ll := g6.ltZ
    have lr := g7.ltZ
    have g2' : i < 412 := g2
    have ll' : 2 * i < 824 := ll
    have lr' : 2 * i + 1 < 824 := lr
    have il : (s54T nds).Nd (2 * i) := ⟨by omega, ll⟩
    have ir : (s54T nds).Nd (2 * i + 1) := ⟨by omega, lr⟩
    obtain ⟨cl1, cl2, cl3⟩ := cr_le54 g6 e4
    obtain ⟨cr1, cr2, cr3⟩ := cr_le54 g7 e5
    -- left child
    obtain ⟨s1, v1⟩ := mv_down hE hA (by omega) g2' hpc
    have w1 := AmtS.inv (walk54 plain hT hJ tl (2 * i) (k - 1) (2 * x) l s1 v1.env il g6 v1.pc v1.at_ (Wk.markZ_mem hm v1.mem)
      (S54LazyAt.frameZ g6 (by omega) (fun _ _ _ a _ => v1.mem _) z6) e4 d2) (Wk.batch_pre tl (k - 1) (2 * x) l)
    set M := wW54 (.join β ((s54T nds).cap i) tl tr) i - cr54 (.join es l r a q) with hM
    have hM' : M + (cE54 * es.length + cH54 * a) + cr54 l + cr54 r = cE54 * (2 * (s54T nds).cap i) + cH54 * (2 * tl.cap) +
        wJoin54 ((s54T nds).cap i) tl.cap (zw54 i) + 15 + wW54 tl (2 * i) + wW54 tr (2 * i + 1) := by
      rw [hM]; simp only [wW54, cr54, tot, Wk.hs, cE54, cH54] at cl2 cr2 ⊢; omega
    simp only [cE54, cH54] at hM'
    rw [Sr.batchP_join, show M = 4 + (M - 4) by omega]
    refine AmtS.steps v1.run le_rfl (w1.bind (by omega) fun u1 L κ1 m1 hκ1 ⟨p1, pre1⟩ => ?_)
    -- right child
    obtain ⟨s2, v2⟩ := mv_right p1.node.env p1.node.at_ (by omega) g2' p1.node.pc
    have f1 : ∀ j, 1 ≤ j → j < 824 → ¬ Sub (2 * i) j → ∀ a, S54Own (s54T nds) j a →
        s2.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun j j1 j2 j3 a ha =>
      (v2.mem _).trans ((chg_own54 p1.node.chg j1 j2 j3 a ha).trans (v1.mem _))
    have w2 := AmtS.inv (walk54 plain hT hJ tr (2 * i + 1) (k - 1) (2 * x + 1) r s2 v2.env ir g7 v2.pc v2.at_
      (Wk.markZ_mem p1.node.mark v2.mem)
      (S54LazyAt.frameZ g7 (by omega) (fun j hj j2 => f1 j (by have := Sub.geZ hj; omega) j2 fun h => Sub.neZ (by omega) h hj) z7)
      e5 d3) (Wk.batch_pre tr (k - 1) (2 * x + 1) r)
    rw [show M - 4 - κ1 = 3 + (M - 7 - κ1) by omega]
    refine AmtS.steps v2.run le_rfl (w2.bind (by omega) fun u2 R κ2 m2 hκ2 ⟨p2, pre2⟩ => ?_)
    -- the node itself
    obtain ⟨s3, v3⟩ := mv_up p2.node.env p2.node.at_ (by omega) g2' p2.node.pc
    rw [if_neg (by omega)] at v3
    have f2 : ∀ j, 1 ≤ j → j < 824 → ¬ Sub (2 * i + 1) j → ∀ a, S54Own (s54T nds) j a →
        s3.getMem (BitVec.ofNat 64 a) = u1.getMem (BitVec.ofNat 64 a) := fun j j1 j2 j3 a ha =>
      (v3.mem _).trans ((chg_own54 p2.node.chg j1 j2 j3 a ha).trans (v2.mem _))
    have f3 : ∀ a, S54Own (s54T nds) i a → s3.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha =>
      (f2 i (by omega) (by omega) (fun h => by have := Sub.geZ h; omega) a ha).trans
        ((v2.mem _).symm.trans (f1 i (by omega) (by omega) (fun h => by have := Sub.geZ h; omega) a ha))
    have nl : S54NodeD (s54T nds) s3 (2 * i) l.es.length L.1.es L.2.1 L.2.2 :=
      S54NodeD.frame il (f2 _ (by omega) ll fun h => by have := Sub.geZ h; omega) p1.node.node
    have nr : S54NodeD (s54T nds) s3 (2 * i + 1) r.es.length R.1.es R.2.1 R.2.2 :=
      S54NodeD.frame ir (fun a _ => v3.mem _) p2.node.node
    have hm0 : 0 < (s54T nds).bt (2 * i) := (s54_mod_ok nds il).1
    have hm1 : 0 < (s54T nds).bt (2 * i + 1) := (s54_mod_ok nds ir).1
    have wt : WaitAt (s54T nds) s3 i a q := by
      obtain ⟨e, ps, rfl, y1, y2, y3⟩ := z3
      refine ⟨e, ps, rfl, (f3 _ (Or.inl ⟨by omega, by omega⟩)).trans y1, (f3 _ (Or.inl ⟨by omega, by omega⟩)).trans y2, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one a with h0 | h0
      · rw [h0] at y3 ⊢
        exact Wk.chain_to (s54_fld_keep (z6.nodeZ (by omega)).bk (nl.bk (by omega)) pre1 le_rfl hm0) ps
          (fun j hj => by simpa [h0] using (z5 _ (List.mem_map.mpr ⟨j, hj, rfl⟩)).1) y3
      · rw [h0] at y3 ⊢
        exact Wk.chain_to (s54_fld_keep (z7.nodeZ (by omega)).bk (nr.bk (by omega)) pre2 le_rfl hm1) ps
          (fun j hj => by simpa [h0] using (z5 _ (List.mem_map.mpr ⟨j, hj, rfl⟩)).2) y3
    have l1 := p1.le1
    have l2 := p1.le2
    have r1 := p2.le1
    have r2 := p2.le2
    have a64 : a < 2 ^ 64 := by
      have := (z6.nodeZ (by omega)).room
      have := (s54_room_le nds il).1
      omega
    have w3 := hJ nds c i k x tl.cap L.1 R.1 L.2.1 R.2.1 L.2.2 R.2.2 es a q s3 plain v3.env hi g2' hask v3.pc v3.at_
      (Wk.markZ_mem p2.node.mark v3.mem) (S54NodeL.frameZ hi f3 z1)
      ((f3 _ (Or.inl ⟨by omega, by omega⟩)).trans z2) wt (d1.mono l1 r1) (by rw [← e2, min_eq_left l1]; exact nl)
      (by rw [← e3, min_eq_left r1]; exact nr) l2 (by omega) p1.le4 p1.le3 a64
    rw [g4] at w3
    simp only [cE54, cH54] at w3
    rw [show M - 7 - κ1 - κ2 = 8 + (M - 15 - κ1 - κ2) by omega]
    refine AmtS.steps v3.run le_rfl (w3.bind (by omega) fun u y κ3 m3 hκ3 ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ => AmtS.pure ?_)
    have far : ∀ j, 2 * (2 * i) ≤ j → j < 824 → ∀ a, S54Own (s54T nds) j a →
        u.getMem (BitVec.ofNat 64 a) = s3.getMem (BitVec.ofNat 64 a) := fun j j1 j2 => chg_own54 q1.chg (by omega) j2 (by omega)
    have kl : Sub i (2 * i) := Sub.upZ (e := 0) (by omega) (Sub.reflZ _)
    have kr : Sub i (2 * i + 1) := Sub.upZ (e := 1) (by omega) (Sub.reflZ _)
    have c3 := v3.postB q1 (R := Sub i) (by rintro j (rfl | rfl | rfl); exacts [Sub.reflZ _, kl, kr])
    have c1 := v1.postB p1.node (R := Sub i) fun j hj => Sub.upZ (e := 0) (by omega) hj
    have c2 := v2.postB p2.node (R := Sub i) fun j hj => Sub.upZ (e := 1) (by omega) hj
    refine ⟨⟨c3.env, (c1.regs.trans c2.regs (fun _ h => h) fun _ h => h).trans c3.regs (fun _ h => h) fun _ h => h,
      (c1.mem.trans c2.mem).trans c3.mem,
      S54ChgN.trans' (S54ChgN.trans' c1.chg c2.chg (fun _ h => h) fun _ h => h) c3.chg (fun _ h => h) fun _ h => h, c3.pc,
      c3.at_, c3.mark, c3.node⟩,
      ⟨hi.2, ⟨q1.node.ents, q1.node.room⟩, ?_, ?_⟩, q4, q5, q6, q8, ?_⟩
    · exact EntN.kid54 (by omega) (EntN.frame54 (u := s3) (by omega) (fun j hj j2 => f2 j (by have := Sub.geZ hj; omega) j2
        fun h => Sub.neZ (by omega) hj h) p1.ent) q2 far
    · exact EntN.kid54 (by omega) (EntN.frame54 (u := s3) (by omega) (fun j _ _ a _ => v3.mem _) p2.ent) q3
        fun j j1 => far j (by omega)
    · have := p1.hard; have := p2.hard
      simp only [tot, Tr.hardAt]; omega
  | .tip _, _, _, _, .join .., _, _, _, _, _, _, _, _, he, _ => he.elim
  | .join .., _, _, _, .tip _, _, _, _, _, _, _, _, _, he, _ => he.elim

/-! ### `BatchTop` -/

/-- `S54BatchTop` with `S54ChgN` (the nonce words of the tip staging change too) and `Signer.Plain c`
(`tipP`/`nodeP` call `c.finish`, which the machine computes as `pure (merkleNodeOf a, 0)`). -/
def S54BatchTop' (W : Tr → Nat → Nat) (cL : Nat) : Prop :=
  ∀ (nds : List (List Node)) (c : Ctx) (t : Tr) (i k x : Nat) (st : PSt) (s : MachineState),
    Signer.Plain c → 2 ≤ i → Fits (s54T nds) c t i k x → SEnv nds s → s.pc = ad MB 81 → AtN (s54T nds) s i → MarkZ s →
    S54LazyAt (s54T nds) s t i st.es.length st → Even t st → Pd t st →
    AmtS s (batchP c t k x st) (W t i - cL * tot st) fun u y κ m =>
      SEnv nds u ∧ RegsPreserved allClob s u ∧ MemEqOutside (S54Wr (s54T nds)) s u ∧
      S54ChgN (s54T nds) (Sub i) s u ∧ u.pc = ad MB 249 ∧ AtN (s54T nds) u i ∧ MarkZ u ∧
      EntT (s54T nds) u i y.1 ∧ S54UseB (s54T nds) u i y.1.es y.2.2 ∧ y.2.2.Nodup ∧
      (∀ j ∈ y.2.2, j < y.1.es.length) ∧ y.2.1 ≤ y.1.es.length ∧
      m + tot st ≤ t.hardAt ∧ κ + cL * tot st ≤ W t i

abbrev s54cB : Nat := cE54 + cH54
def s54W_B (t : Tr) (i : Nat) : Nat := wW54 t i + cH54 * t.cap

theorem s54_batch_top_of (hT : S54TipStmt) (hJ : S54JoinStmt) : S54BatchTop' s54W_B s54cB := by
  intro nds c t i k x st s plain hi2 hF hE hpc hA hm hz he hd
  obtain ⟨a1, a2, -⟩ := cr_le54 hF he
  have key : s54cB * tot st ≤ cr54 st + cH54 * t.cap := by
    have e := Wk.tot_hs he
    have x1 : cH54 * st.es.length ≤ cH54 * t.cap := Nat.mul_le_mul_left _ a1
    rw [cr54, e]; simp only [s54cB, cE54, cH54] at x1 ⊢; omega
  have hi : (s54T nds).Nd i := ⟨hi2, hF.ltZ⟩
  have w := walk54 plain hT hJ t i k x st s hE hi hF hpc hA hm hz he hd
  refine w.mono (by unfold s54W_B; omega) fun u y κ m hκ p => ⟨p.node.env, p.node.regs, p.node.mem, p.node.chg, p.node.pc,
    p.node.at_, p.node.mark, p.ent.t, p.node.node.use, p.node.node.nodup, p.node.node.lt, p.node.node.le, p.hard, ?_⟩
  unfold s54W_B; omega

/-! ### The budget for tree 3 -/

def budB : Tr → Bool
  | .join _ _ tl tr => decide (s54W_B tl 2 + s54W_B tr 3 ≤ 600000000 ∧ tl.hardAt + tr.hardAt ≤ 1000000)
  | .tip _ => true

theorem budB_ok : budB (htShape 3) = true := by decide +kernel

theorem s54_budget_B : ∀ β n tl tr, htShape 3 = .join β n tl tr →
    s54W_B tl 2 + s54W_B tr 3 ≤ 600000000 ∧ tl.hardAt + tr.hardAt ≤ 1000000 := by
  intro β n tl tr h
  have := budB_ok
  rw [h, budB] at this
  exact of_decide_eq_true this

/-! ### Words, twins and residue buckets -/

theorem bOut {s t : MachineState} {rs : List (Nat × Nat)} (h : MemEqOutside rs s t) {x : Nat} (hx : x < MEMORY_BYTES)
    (hr : ∀ r ∈ rs, x < r.1 ∨ r.2 ≤ x) : t.getMem (BitVec.ofNat 64 x) = s.getMem (BitVec.ofNat 64 x) :=
  h _ fun r h' => by rw [tn hx.le]; exact hr r h'

theorem bor48' {m : Nat} (h : m < 2 ^ 48) : 2 ^ 48 ||| m = 2 ^ 48 + m := by
  have := Nat.two_pow_add_eq_or_of_lt h 1
  rw [Nat.mul_one] at this; exact this.symm
theorem bor48 {w : Nat} (h : w < 2 ^ 49) : w ||| 2 ^ 48 = 2 ^ 48 + w % 2 ^ 48 := by
  have h0 : w % 2 ^ 48 < 2 ^ 48 := Nat.mod_lt _ (by decide)
  by_cases c : w < 2 ^ 48
  · rw [Nat.mod_eq_of_lt c, Nat.or_comm, bor48' c]
  · have e : w = 2 ^ 48 ||| w % 2 ^ 48 := by rw [bor48' h0]; omega
    conv_lhs => rw [e]
    rw [Nat.or_comm, ← Nat.or_assoc, Nat.or_self, bor48' h0]

theorem bkey_iff {s : MachineState} {eb : Nat} {es : List PEnt} (h : EntsAt s eb es) {x y : Nat} (hx : x < es.length) (hy : y < es.length) :
    keyAt s eb x = keyAt s eb y ↔ (es.getD x default).v = (es.getD y default).v := by
  obtain ⟨⟨a0, a1, a2⟩, _⟩ := h x hx
  obtain ⟨⟨b0, b1, b2⟩, _⟩ := h y hy
  unfold keyAt
  rw [a0, a1, b0, b1]
  constructor
  · intro e
    have l1 := (nodeLo1 (es.getD x default).v).isLt
    have l2 := (nodeLo1 (es.getD y default).v).isLt
    exact node_eq_of_parts (BitVec.eq_of_toNat_eq (by omega)) (BitVec.eq_of_toNat_eq (by omega)) (a2.trans b2.symm)
  · intro e; rw [e]

theorem bdup_iff {s : MachineState} {eb : Nat} {es : List PEnt} (h : EntsAt s eb es) {j : Nat} (hj : j < es.length) :
    Dup (keyAt s eb) es.length j ↔ Twin es j := by
  have g : ∀ x (hx : x < es.length), (es.map PEnt.v)[x]'(by simpa using hx) = (es.getD x default).v := fun x hx => by
    rw [List.getElem_map, List.getD_eq_getElem _ _ hx]
  unfold Twin
  rw [show (1 < (es.map PEnt.v).count (es.getD j default).v) ↔ 2 ≤ (es.map PEnt.v).count (es.getD j default).v from Iff.rfl,
    ← List.duplicate_iff_two_le_count, List.duplicate_iff_exists_distinct_get]
  constructor
  · rintro ⟨y, hy, hne, hk⟩
    have hk := (bkey_iff h hy hj).mp hk
    rcases Nat.lt_or_gt_of_ne hne with hl | hl
    · exact ⟨⟨y, by simpa using hy⟩, ⟨j, by simpa using hj⟩, hl, by rw [List.get_eq_getElem, g y hy]; exact hk.symm,
        by rw [List.get_eq_getElem, g j hj]⟩
    · exact ⟨⟨j, by simpa using hj⟩, ⟨y, by simpa using hy⟩, hl, by rw [List.get_eq_getElem, g j hj],
        by rw [List.get_eq_getElem, g y hy]; exact hk.symm⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, hl, e1, e2⟩
    have hx : x < es.length := by simpa using hx
    have hy : y < es.length := by simpa using hy
    have hl : x < y := hl
    rw [List.get_eq_getElem, g x hx] at e1
    rw [List.get_eq_getElem, g y hy] at e2
    by_cases c : x = j
    · exact ⟨y, hy, by omega, (bkey_iff h hy hj).mpr e2.symm⟩
    · exact ⟨x, hx, c, (bkey_iff h hx hj).mpr e1.symm⟩

theorem bcount_pos {es : List PEnt} {j : Nat} (hj : j < es.length) : 0 < (es.map PEnt.v).count (es.getD j default).v :=
  List.count_pos_iff.mpr (List.mem_map.mpr ⟨es.getD j default, by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj, rfl⟩)

theorem blone_snoc {es : List PEnt} (d : List Nat) {j : Nat} (hj : j < es.length) [Decidable (Twin es j)] :
    loneP es (d ++ [j]) = if Twin es j then loneP es d else loneP es d ++ [j] := by
  have h0 := bcount_pos hj
  unfold loneP
  rw [List.filter_append]
  by_cases h : Twin es j
  · have h' : 1 < (es.map PEnt.v).count (es.getD j default).v := h
    rw [if_pos h, List.filter_singleton, show ((es.map PEnt.v).count (es.getD j default).v == 1) = false from
      beq_false_of_ne (by omega), cond_false, List.append_nil]
  · have h' : ¬ 1 < (es.map PEnt.v).count (es.getD j default).v := h
    rw [if_neg h, List.filter_singleton, show ((es.map PEnt.v).count (es.getD j default).v == 1) = true from
      beq_iff_eq.mpr (by omega), cond_true]

theorem inRes_snoc {m x j : Nat} {es : List PEnt} {L : List Nat} :
    inResidue m es (L ++ [j]) x = if (es.getD j default).v.toNat % m = x then inResidue m es L x ++ [j] else inResidue m es L x := by
  unfold inResidue
  rw [List.filter_append, List.filter_cons, List.filter_nil]
  by_cases c : (es.getD j default).v.toNat % m = x
  · rw [if_pos c, if_pos (by simpa using c)]
  · rw [if_neg c, if_neg (by simpa using c), List.append_nil]

/-- What `ms_link` does to the memory, on `m` residue buckets. -/
structure LnkM (f B eb m n j x : Nat) (l : List Nat) (s t : MachineState) : Prop where
  bw : t.getMem (BitVec.ofNat 64 (B + 8 * x)) = BitVec.ofNat 64 (hd1 (l ++ [j]) + 2 ^ 32 * (j + 1))
  bo : ∀ y < m, y ≠ x → t.getMem (BitVec.ofNat 64 (B + 8 * y)) = s.getMem (BitVec.ofNat 64 (B + 8 * y))
  v0 : ∀ k < n, t.getMem (BitVec.ofNat 64 (eb + 24 * k)) = s.getMem (BitVec.ofNat 64 (eb + 24 * k))
  v1 : ∀ k < n, t.getMem (BitVec.ofNat 64 (eb + 24 * k + 8)) = s.getMem (BitVec.ofNat 64 (eb + 24 * k + 8))
  v2 : ∀ k < n, Sr.lw t eb k = Sr.lw s eb k + if l.getLast? = some k then 2 ^ f * (j + 1) else 0

theorem last0 {f : Nat} {s : MachineState} {eb : Nat} : ∀ {l : List Nat} {k : Nat}, Chain f s eb l → l.getLast? = some k →
    fld f s eb k = 0
  | [], _, _, h => by simp at h
  | [a], _, hc, hk => by simp at hk; rw [← hk]; exact hc.1
  | a :: a' :: l, _, hc, hk => by rw [List.getLast?_cons_cons] at hk; exact last0 hc.2 hk

theorem LnkM.spec {f B eb m j : Nat} {es : List PEnt} {L : List Nat} {s t : MachineState} (hm : 0 < m)
    (h : LnkM f B eb m es.length j ((es.getD j default).v.toNat % m) (inResidue m es L ((es.getD j default).v.toNat % m)) s t)
    (hf : f = 32 ∨ f = 48) (hE : EntsAt s eb es) (h16 : es.length < 2 ^ 16) (hj : j < es.length) (hL : ∀ k ∈ L, k < es.length) (hn : L.Nodup)
    (hjL : j ∉ L) (h0 : fld f s eb j = 0) (hB : S54Bkts f s B eb m es L) :
    EntsAt t eb es ∧ S54Bkts f t B eb m es (L ++ [j]) ∧ (∀ g, g = 32 ∨ g = 48 → g ≠ f → SameF g s t eb es.length) ∧
      ∀ k < es.length, k ∉ L → fld f t eb k = fld f s eb k := by
  generalize hx : (es.getD j default).v.toNat % m = x at *
  have hx2 : x < m := by rw [← hx]; exact Nat.mod_lt _ hm
  have inL : ∀ {y k}, k ∈ inResidue m es L y → k ∈ L := fun hk => (List.mem_filter.mp hk).1
  obtain ⟨-, hC⟩ := hB x hx2
  have lt64 : ∀ k, Sr.lw s eb k < 2 ^ 64 := fun k => (s.getMem _).isLt
  have key : ∀ k < es.length, Sr.lw t eb k % 2 ^ 32 = Sr.lw s eb k % 2 ^ 32 ∧ (∀ g, g = 32 ∨ g = 48 → g ≠ f → fld g t eb k = fld g s eb k) ∧
      fld f t eb k = if (inResidue m es L x).getLast? = some k then j + 1 else fld f s eb k := by
    intro k hk
    have e := h.v2 k hk
    by_cases c : (inResidue m es L x).getLast? = some k
    · rw [if_pos c] at e ⊢
      have z := last0 hC c
      have l64 := lt64 k
      unfold fld at z ⊢
      rw [e]
      rcases hf with rfl | rfl
      · exact ⟨by omega, fun g hg hne => by obtain rfl : g = 48 := by omega
                                            omega, by omega⟩
      · exact ⟨by omega, fun g hg hne => by obtain rfl : g = 32 := by omega
                                            omega, by omega⟩
    · rw [if_neg c, Nat.add_zero] at e
      rw [if_neg c]; unfold fld; rw [e]; exact ⟨rfl, fun _ _ _ => rfl, rfl⟩
  have notlast : ∀ k, k ∉ inResidue m es L x → (inResidue m es L x).getLast? ≠ some k := fun k hk e => hk (List.mem_of_getLast? e)
  refine ⟨fun k hk => ?_, fun y hy => ?_, fun g hg hne k hk => (key k hk).2.1 g hg hne, fun k hk hkL => ?_⟩
  · obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := hE k hk
    exact ⟨⟨(h.v0 k hk).trans a1, (h.v1 k hk).trans a2, a3⟩, (key k hk).1.trans a4, a5⟩
  · rw [inRes_snoc, hx]
    by_cases c : x = y
    · subst c
      rw [if_pos rfl]
      refine ⟨by rw [h.bw, List.reverse_append]; rfl, chain_snoc (hn.filter _) hC ?_ fun k hk => (key k (hL k (inL hk))).2.2⟩
      rw [(key j hj).2.2, if_neg (notlast j (fun e => hjL (inL e)))]; exact h0
    · rw [if_neg c]
      refine ⟨(h.bo y hy (Ne.symm c)).trans (hB y hy).1, (hB y hy).2.congr fun k hk => ?_⟩
      rw [(key k (hL k (inL hk))).2.2, if_neg (notlast k (fun e => c ?_))]
      have e1 := (List.mem_filter.mp hk).2
      have e2 := (List.mem_filter.mp e).2
      simp only [beq_iff_eq] at e1 e2
      omega
  · rw [(key k hk).2.2, if_neg (notlast k (fun e => hkL (inL e)))]

/-- **`ms_link`** on `m` residue buckets at `B`: the list `L` gets `j` at its end. -/
theorem link_m {s : MachineState} (hpc : s.pc = S54_PC_ms_link) {i j f eb B m k sh : Nat} {es : List PEnt} {L : List Nat}
    (hi : i < 2 ^ 64) (hf : f = 32 ∨ f = 48) (hm1 : 1 ≤ m) (hm20 : m ≤ 2 ^ 20) (hk : k < m) (hsh : sh < 64)
    (r8 : s.getReg .x8 = BitVec.ofNat 64 i) (r18 : s.getReg .x18 = 24#64) (r10 : s.getReg .x10 = BitVec.ofNat 64 j)
    (r13 : s.getReg .x13 = BitVec.ofNat 64 eb) (r14 : s.getReg .x14 = BitVec.ofNat 64 f)
    (r31 : s.getReg .x31 = 0#64 ∨ s.getReg .x31 = BitVec.ofNat 64 (m + k * 2 ^ 32))
    (h31a : s.getReg .x31 = 0#64 → m = 1) (h31b : s.getReg .x31 ≠ 0#64 → k = 2 ^ 64 % m)
    (w40 : s.getMem (s.getReg .x9 + 40#64) = BitVec.ofNat 64 sh) (v40 : safeAccessValid (s.getReg .x9 + 40#64) 8 = true)
    (hB : BitVec.ofNat 64 i <<< sh + s.getReg .x15 = BitVec.ofNat 64 B)
    (e8 : eb % 8 = 0) (eR : eb + 24 * es.length ≤ VM_LO) (B8 : B % 8 = 0) (BR : B + 8 * m ≤ VM_LO)
    (sep : eb + 24 * es.length ≤ B ∨ B + 8 * m ≤ eb) (h16 : es.length < 2 ^ 16)
    (hE : EntsAt s eb es) (hj : j < es.length) (hL : ∀ k ∈ L, k < es.length) (hn : L.Nodup) (hjL : j ∉ L)
    (h0 : fld f s eb j = 0) (hBk : S54Bkts f s B eb m es L) :
    ∃ t n c, n ≤ 35 ∧ SafeSteps s54KgImage s n c t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      EntsAt t eb es ∧ S54Bkts f t B eb m es (L ++ [j]) ∧ (∀ g, g = 32 ∨ g = 48 → g ≠ f → SameF g s t eb es.length) ∧
      (∀ k < es.length, k ∉ L → fld f t eb k = fld f s eb k) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29, .x30] s t ∧
      MemEqOutside [(B, B + 8 * m), (eb, eb + 24 * es.length)] s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hV : VM_LO = 0xf80000 := rfl
  obtain ⟨⟨E0, E1, E2⟩, -⟩ := hE j hj
  have LS := fun t H => LnkM.spec (t := t) (by omega) H hf hE h16 hj hL hn hjL h0 hBk
  have hx2 : (es.getD j default).v.toNat % m < m := Nat.mod_lt _ (by omega)
  obtain ⟨W, hC⟩ := hBk _ hx2
  have ll : ∀ k ∈ inResidue m es L ((es.getD j default).v.toNat % m), k < es.length := fun k hk =>
    hL k (List.mem_filter.mp hk).1
  have d1 := hd1_lt ll
  have d2 := hd1_lt (l := (inResidue m es L ((es.getD j default).v.toNat % m)).reverse) (n := es.length)
    (fun k hk => ll k (List.mem_reverse.mp hk))
  have R := s54_ms_link_safe s hpc i j f eb B m k sh (es.getD j default).v hi (by omega) hf hm1 hm20 hk hsh
    r8 r18 r10 r13 r14 r31 h31a h31b w40 v40 hB e8 (by omega) B8 BR E0 E1 E2 (by
      dsimp only
      refine ⟨_, _, lt_of_le_of_lt d1 h16, lt_of_le_of_lt d2 h16, W.trans (by rw [Nat.mul_comm]), fun _ => ⟨by omega, by omega⟩⟩)
  dsimp only at R
  obtain ⟨t, n, c, hn35, -, run, pc, -, bw, fz, regs, mo⟩ := R
  generalize hx : (es.getD j default).v.toNat % m = x at *
  generalize hl : inResidue m es L x = l at *
  have htl : (s.getMem (BitVec.ofNat 64 (B + 8 * x))).toNat / 2 ^ 32 = hd1 l.reverse := by
    rw [W, bv_ofNat_toNat_of_lt (by omega)]; omega
  rw [htl] at bw fz mo
  refine ⟨t, n, c, hn35, run, pc, ?_⟩
  have fin : LnkM f B eb m es.length j x l s t → _ := fun H =>
    have S := LS t H
    (⟨S.1, S.2.1, S.2.2.1, S.2.2.2, regs, fun a ha => mo a fun r hr => by
      have a1 := ha _ List.mem_cons_self
      have a2 := ha (eb, eb + 24 * es.length) (by simp)
      dsimp only at a1 a2
      split_ifs at hr with hz
      · rcases List.mem_cons.mp hr with rfl | hr
        · dsimp only; omega
        · rw [List.mem_singleton.mp hr]; dsimp only; omega
      · rw [List.mem_singleton.mp hr]; dsimp only; omega⟩ :
      EntsAt t eb es ∧ S54Bkts f t B eb m es (L ++ [j]) ∧ (∀ g, g = 32 ∨ g = 48 → g ≠ f → SameF g s t eb es.length) ∧
      (∀ k < es.length, k ∉ L → fld f t eb k = fld f s eb k) ∧ RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29, .x30] s t ∧
      MemEqOutside [(B, B + 8 * m), (eb, eb + 24 * es.length)] s t)
  apply fin
  rcases List.eq_nil_or_concat l with rfl | ⟨l', z, rfl⟩
  · -- an empty bucket
    have keep : ∀ a, a < MEMORY_BYTES → (a < B + 8 * x ∨ B + 8 * x + 8 ≤ a) →
        t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h =>
      bOut mo ha fun r hr => by
        simp only [List.reverse_nil, hd1, lt_irrefl, ↓reduceIte, List.mem_singleton] at hr
        rw [hr]; exact h
    refine ⟨?_, fun y hy hne => keep _ (by omega) (by omega), fun k hk => keep _ (by omega) (by omega),
      fun k hk => keep _ (by omega) (by omega), fun k hk => ?_⟩
    · rw [bw, if_pos (by rfl)]; congr 1; simp only [List.nil_append, hd1]; ring
    · simp only [List.getLast?_nil, reduceCtorEq, ↓reduceIte, Nat.add_zero]
      unfold Sr.lw; rw [keep _ (by omega) (by omega)]
  · -- after the last entry `z`
    rw [List.concat_eq_append] at *
    have rz : hd1 (l' ++ [z]).reverse = z + 1 := by rw [List.reverse_append]; rfl
    rw [rz] at bw fz mo d2
    have hz : z < es.length := ll z (by simp)
    rw [if_neg (by omega)] at bw
    rw [if_pos (by omega), Nat.add_sub_cancel] at mo
    have fz := fz (by omega)
    rw [Nat.add_sub_cancel] at fz
    have keep : ∀ a, a < MEMORY_BYTES → (a < B + 8 * x ∨ B + 8 * x + 8 ≤ a) →
        (a < eb + 24 * z + 16 ∨ eb + 24 * z + 24 ≤ a) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) :=
      fun a ha h h' => bOut mo ha fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hr
        · exact h
        · rw [List.mem_singleton.mp hr]; exact h'
    have hh : hd1 (l' ++ [z] ++ [j]) = hd1 (l' ++ [z]) := by cases l' <;> rfl
    have z0 : fld f s eb z = 0 := last0 hC (by simp)
    refine ⟨?_, fun y hy hne => keep _ (by omega) (by omega) (by omega), fun k hk => keep _ (by omega) (by omega) (by omega),
      fun k hk => keep _ (by omega) (by omega) (by omega), fun k hk => ?_⟩
    · rw [bw, W, bv_ofNat_toNat_of_lt (by omega), hh]; congr 1; omega
    · rw [List.getLast?_append, List.getLast?_singleton, Option.some_or]
      by_cases c : z = k
      · subst c
        rw [if_pos rfl]; unfold Sr.lw
        rw [fz]
        exact or_fld hf (by omega) z0
      · rw [if_neg (fun e => c (Option.some.inj e)), Nat.add_zero]; unfold Sr.lw
        rw [keep _ (by omega) (by omega) (by omega)]

/-! ### `m2_tw` / `m2_lists` blocks (ms 219–248) -/

shrincs_block tA := symRun {} ((CODE_ms_search.drop 219).take 4) 0x1000#64 4
shrincs_block tB := symRun {} ((CODE_ms_search.drop 223).take 1) 0x1000#64 1
shrincs_block tC := symRun {} ((CODE_ms_search.drop 224).take 3) 0x1000#64 3
shrincs_block tD := symRun {} ((CODE_ms_search.drop 227).take 6) 0x1000#64 6
shrincs_block tZ := symRun {} ((CODE_ms_search.drop 233).take 3) 0x1000#64 3
shrincs_block tE := symRun {} ((CODE_ms_search.drop 236).take 4) 0x1000#64 4
shrincs_block tF := symRun {} ((CODE_ms_search.drop 240).take 1) 0x1000#64 1
shrincs_block tG := symRun {} ((CODE_ms_search.drop 241).take 6) 0x1000#64 6
shrincs_block tH := symRun {} ((CODE_ms_search.drop 248).take 1) 0x1000#64 1


abbrev BOK (a : Word) : Prop := safeAccessValid a 8 = true

theorem qA (s : MachineState) (hpc : s.pc = ad MB 219) :
    ∃ t, SafeSteps s54KgImage s 4 4 t ∧ t.pc = ad MB (if s.getReg .x8 &&& 1#64 = 0#64 then 227 else 223) ∧
      t.getReg .x7 = 0#64 ∧ t.getReg .x31 = 0#64 ∧ RegsPreserved [.x7, .x28, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_safe_reloc tA rfl (CodeAt.sub codeAt_ms_search 219 4 (by decide)) s hpc (by trivial), ?_, (rfl), (rfl),
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [tA.res, E.eval, BinOp.eval, CmpOp.eval]; exact pcT (cE _ _) rfl rfl

theorem qB (s : MachineState) (hpc : s.pc = ad MB 223) :
    ∃ t, SafeSteps s54KgImage s 1 1 t ∧ t.pc = ad MB (if ¬ (s.getReg .x8).toNat < (s.getReg .x23).toNat then 227 else 224) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_safe_reloc tB rfl (CodeAt.sub codeAt_ms_search 223 1 (by decide)) s hpc (by trivial), ?_,
    fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [tB.res, E.eval, BinOp.eval, CmpOp.eval]; exact pcT (cV _ _) rfl rfl

theorem qC (s : MachineState) (hpc : s.pc = ad MB 224) (h8 : (s.getReg .x9).toNat % 8 = 0) (h0 : BOK (s.getReg .x9 + 24#64))
    (h4 : safeAccessValid (s.getReg .x9 + 24#64) 4 = true) :
    ∃ t, SafeSteps s54KgImage s 3 3 t ∧ t.pc = ad MB 227 ∧
      t.getReg .x7 = BitVec.ofNat 64 ((s.getMem (s.getReg .x9 + 24#64)).toNat % 2 ^ 32) + 18446744073709551615#64 ∧
      t.getReg .x31 = s.getMem (s.getReg .x9 + 24#64) ∧
      RegsPreserved [.x7, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_safe_reloc tC rfl (CodeAt.sub codeAt_ms_search 224 3 (by decide)) s hpc ?_, ?_, ?_, (rfl),
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligsSafe, tC.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨h8, h4, h0⟩
  · rw [SymState.toState_pc]; dsimp only [tC.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · simp only [SymState.toState_getReg, tC.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval]
    congr 1
    apply BitVec.eq_of_toNat_eq
    show ((extractWord32 _ 0).zeroExtend 64).toNat = _
    rw [extractWord32_zeroExtend_toNat, bv_ofNat_toNat_of_lt (by omega)]
    simp

theorem qD (s : MachineState) (hpc : s.pc = ad MB 227) (h40 : BOK (s.getReg .x9 + 40#64)) (h56 : BOK (s.getReg .x9 + 56#64)) :
    ∃ t, SafeSteps s54KgImage s 6 6 t ∧ t.pc = ad MB 233 ∧
      t.getReg .x5 = s.getReg .x8 <<< ((s.getMem (s.getReg .x9 + 40#64)).toNat % 64) + s.getMem (s.getReg .x9 + 56#64) ∧
      t.getReg .x6 = s.getReg .x8 <<< ((s.getMem (s.getReg .x9 + 40#64)).toNat % 64) + s.getMem (s.getReg .x9 + 56#64) +
        s.getReg .x7 <<< 3 ∧
      t.getReg .x15 = s.getMem (s.getReg .x9 + 56#64) ∧
      RegsPreserved [.x5, .x6, .x15] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_safe_reloc tD rfl (CodeAt.sub codeAt_ms_search 227 6 (by decide)) s hpc ?_, ?_, (rfl), (rfl), (rfl),
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligsSafe, tD.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨h56, h40⟩
  · rw [SymState.toState_pc]; dsimp only [tD.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem qZ (s : MachineState) (hpc : s.pc = ad MB 233) (h0 : BOK (s.getReg .x5)) :
    ∃ t, SafeSteps s54KgImage s 3 3 t ∧
      t.pc = ad MB (if ¬ (s.getReg .x6).toNat < (s.getReg .x5 + 8#64).toNat then 233 else 236) ∧
      t.getReg .x5 = s.getReg .x5 + 8#64 ∧ RegsPreserved [.x5] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x5 then 0#64 else s.getMem a := by
  refine ⟨_, symRun_safe_reloc tZ rfl (CodeAt.sub codeAt_ms_search 233 3 (by decide)) s hpc ?_, ?_, (rfl),
    SymState.regsPreserved rfl s _, fun a => ?_⟩
  · simp only [Result.obligsSafe, tZ.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]
    exact h0
  · rw [SymState.toState_pc]; dsimp only [tZ.res, E.eval, BinOp.eval, CmpOp.eval]; exact pcT (cV _ _) rfl rfl
  · simp only [SymState.toState_getMem, tZ.res, memEval, Addr.eval, E.eval, BitVec.add_zero]

theorem qE (s : MachineState) (hpc : s.pc = ad MB 236) :
    ∃ t, SafeSteps s54KgImage s 4 4 t ∧ t.pc = ad MB 240 ∧ t.getReg .x11 = 1245184#64 ∧
      t.getReg .x12 = s.getReg .x26 <<< 3 + 1245184#64 ∧ t.getReg .x14 = 48#64 ∧
      RegsPreserved [.x11, .x12, .x14] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_safe_reloc tE rfl (CodeAt.sub codeAt_ms_search 236 4 (by decide)) s hpc (by trivial), ?_, (rfl), ?_, (rfl),
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · rw [SymState.toState_pc]; dsimp only [tE.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · simp only [SymState.toState_getReg, tE.res, RegFile.get, E.eval, BinOp.eval]; rfl

theorem qF (s : MachineState) (hpc : s.pc = ad MB 240) :
    ∃ t, SafeSteps s54KgImage s 1 1 t ∧
      t.pc = ad MB (if ¬ (s.getReg .x11).toNat < (s.getReg .x12).toNat then 249 else 241) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_safe_reloc tF rfl (CodeAt.sub codeAt_ms_search 240 1 (by decide)) s hpc (by trivial), ?_,
    fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [tF.res, E.eval, BinOp.eval, CmpOp.eval]; exact pcT (cV _ _) rfl rfl

theorem qG (s : MachineState) (hpc : s.pc = ad MB 241) (h11 : BOK (s.getReg .x11))
    (hA8 : (s.getReg .x13 + s.getMem (s.getReg .x11) * s.getReg .x18).toNat % 8 = 0)
    (hV : safeAccessValid (s.getReg .x13 + s.getMem (s.getReg .x11) * s.getReg .x18 + 22#64) 2 = true) :
    ∃ t, SafeSteps s54KgImage s 6 9 t ∧
      t.pc = ad MB (if ¬ (s.getMem (s.getReg .x13 + s.getMem (s.getReg .x11) * s.getReg .x18 + 16#64)).toNat / 2 ^ 48 % 2 ^ 16 = 0
        then 240 else 247) ∧
      t.getReg .x10 = s.getMem (s.getReg .x11) ∧ t.getReg .x11 = s.getReg .x11 + 8#64 ∧
      RegsPreserved [.x5, .x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_safe_reloc tG rfl (CodeAt.sub codeAt_ms_search 241 6 (by decide)) s hpc ?_, ?_, (rfl), (rfl),
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligsSafe, tG.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨hA8, hV, h11⟩
  · rw [SymState.toState_pc]; dsimp only [tG.res, E.eval, BinOp.eval, CmpOp.eval]
    refine pcT ?_ rfl rfl
    rw [cN]
    show (¬ (extractHalfword _ 3).zeroExtend 64 = 0#64) ↔ _
    rw [← BitVec.toNat_inj, extractHalfword_zeroExtend_toNat]; rfl

theorem qH (s : MachineState) (hpc : s.pc = ad MB 248) :
    ∃ t, SafeSteps s54KgImage s 1 1 t ∧ t.pc = ad MB 240 ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_safe_reloc tH rfl (CodeAt.sub codeAt_ms_search 248 1 (by decide)) s hpc (by trivial), ?_,
    fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [tH.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

/-- A `jal ra` at word `k` of the search. -/
theorem bcall {k : Nat} (hk : k < 279) {w : BitVec 32} {off : BitVec 21} {tgt : Word}
    (hw : (CODE_ms_search.drop k).take 1 = [w]) (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (ht : ad MB k + signExtend21 off = tgt) (s : MachineState) (hpc : s.pc = ad MB k) :
    ∃ t, SafeSteps s54KgImage s 1 1 t ∧ t.pc = tgt ∧ t.getReg .x1 &&& ~~~1#64 = ad MB (k + 1) ∧
      RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u, h1, p1, _, r1, g1, m1⟩ := s54_call_safe (hw ▸ CodeAt.sub codeAt_ms_search k 1 (by simp [CODE_ms_search]; omega))
    hd ht s hpc
  exact ⟨u, h1, p1, by rw [r1]; unfold ad; rw [BitVec.add_assoc, ad8, Nat.mul_succ], g1, m1⟩

theorem rowB (nds : List (List Node)) {i : Nat} (h1 : 1 ≤ i) (hi : i < 824) :
    S54_TAB_HI ≤ (s54T nds).row i ∧ (s54T nds).row i + 64 ≤ MEMORY_BYTES := by
  have hl : i.log2 < 10 := (Nat.log2_lt (by omega)).mpr (by omega)
  unfold Tab.row; simp only [s54T, KG_SP69, S54_TAB_HI, MEMORY_BYTES]; omega

/-- The bucket-clearing loop (ms 233–235) on `n` words from `a`. -/
theorem zloop : ∀ (n : Nat) (s : MachineState) (a : Nat), s.pc = ad MB 233 → s.getReg .x5 = BitVec.ofNat 64 a →
    s.getReg .x6 = BitVec.ofNat 64 (a + 8 * n - 8) → a % 8 = 0 → 1 ≤ n → a + 8 * n ≤ VM_LO →
    ∃ t, SafeSteps s54KgImage s (3 * n) (3 * n) t ∧ t.pc = ad MB 236 ∧ RegsPreserved [.x5] s t ∧
      (∀ k < n, t.getMem (BitVec.ofNat 64 (a + 8 * k)) = 0#64) ∧ MemEqOutside [(a, a + 8 * n)] s t
  | 0, _, _, _, _, _, _, h, _ => absurd h (by decide)
  | n + 1, s, a, hpc, h5, h6, h8, _, hV => by
    have hV' : VM_LO = 0xf80000 := rfl
    obtain ⟨t, run, pc, x5, regs, mem⟩ := qZ s hpc (by rw [h5]; exact ok_lo h8 (by omega))
    rw [h5, h6, ad8, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at pc
    rw [h5, ad8] at x5
    have keep : ∀ x, x < MEMORY_BYTES → x ≠ a → t.getMem (BitVec.ofNat 64 x) = s.getMem (BitVec.ofNat 64 x) := fun x hx hne => by
      rw [mem, h5, if_neg (ne' (by omega) (by unfold MEMORY_BYTES; omega) hne)]
    have z0 : t.getMem (BitVec.ofNat 64 a) = 0#64 := by rw [mem, h5, if_pos rfl]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [if_neg (by omega)] at pc
      refine ⟨t, run, pc, regs, fun k hk => by obtain rfl : k = 0 := by omega
                                               simpa using z0, fun x hx => (mem x).trans ?_⟩
      rw [if_neg]
      rintro rfl
      rw [h5] at hx
      have := hx _ List.mem_cons_self
      rw [tn (by unfold MEMORY_BYTES; omega)] at this; dsimp only at this; omega
    · rw [if_pos (by omega)] at pc
      obtain ⟨u, run2, pc2, regs2, z2, o2⟩ := zloop n t (a + 8) pc x5
        (by rw [regs .x6 (by decide), h6]; congr 1; omega) (by omega) hn (by omega)
      refine ⟨u, by rw [show 3 * (n + 1) = 3 + 3 * n by ring]; exact run.trans run2, pc2,
        regs.trans regs2 (fun _ h => h) (fun _ h => h), fun k hk => ?_, fun x hx => ?_⟩
      · rcases Nat.eq_zero_or_pos k with rfl | hk0
        · rw [Nat.mul_zero, Nat.add_zero, o2 _ (fun r hr => by
            rw [List.mem_singleton.mp hr, tn (by unfold MEMORY_BYTES; omega)]; dsimp only; omega), z0]
        · have := z2 (k - 1) (by omega)
          rwa [show a + 8 + 8 * (k - 1) = a + 8 * k by omega] at this
      · have a1 := hx _ List.mem_cons_self
        dsimp only at a1
        rw [o2 x (fun r hr => by rw [List.mem_singleton.mp hr]; dsimp only; omega), mem, if_neg]
        rintro rfl; rw [h5, tn (by unfold MEMORY_BYTES; omega)] at a1; omega

/-! ### The used entries go to the buckets (ms 240–248) -/

/-- What the loop over the used entries does not change; `M` buckets at `ub`, `x31` the mod word. -/
structure UC54 (nds : List (List Node)) (i eb ub M : Nat) (es : List PEnt) (out : List Nat) (s : MachineState) : Prop where
  env : SEnv nds s
  nd : (s54T nds).Nd i
  at_ : AtN (s54T nds) s i
  e8 : eb % 8 = 0
  eb0 : 0x190000 ≤ eb
  ebR : eb + 24 * es.length ≤ S54_ENT_HI
  u8 : ub % 8 = 0
  ub0 : S54_TAB_LO ≤ ub
  ubR : ub + 8 * M ≤ S54_TAB_HI
  m1 : 1 ≤ M
  m20 : M ≤ 2 ^ 20
  len : es.length < 2 ^ 16
  arr : Arr s aES out
  olen : out.length ≤ 11264
  lt : ∀ j ∈ out, j < es.length
  nodup : out.Nodup
  x12 : s.getReg .x12 = BitVec.ofNat 64 (aES + 8 * out.length)
  x13 : s.getReg .x13 = BitVec.ofNat 64 eb
  x14 : s.getReg .x14 = BitVec.ofNat 64 48
  hB : BitVec.ofNat 64 i <<< s54Sh i + s.getReg .x15 = BitVec.ofNat 64 ub
  k31 : ∃ k < M, (s.getReg .x31 = 0#64 ∨ s.getReg .x31 = BitVec.ofNat 64 (M + k * 2 ^ 32)) ∧
    (s.getReg .x31 = 0#64 → M = 1) ∧ (s.getReg .x31 ≠ 0#64 → k = 2 ^ 64 % M)

/-- Before the next used entry; `d`: entries done. -/
structure UI54 (eb ub M : Nat) (es : List PEnt) (s0 s : MachineState) (d : List Nat) : Prop where
  pc : s.pc = ad MB 240
  x11 : s.getReg .x11 = BitVec.ofNat 64 (aES + 8 * d.length)
  regs : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30] s0 s
  ents : EntsAt s eb es
  us : ∀ j < es.length, j ∉ d → (fld 48 s eb j = 0 ↔ ¬ Twin es j)
  bk : S54Bkts 48 s ub eb M es (loneP es d)
  f32 : SameF 32 s0 s eb es.length
  fr : MemEqOutside [(ub, ub + 8 * M), (eb, eb + 24 * es.length)] s0 s

theorem w24 (j : Nat) : BitVec.ofNat 64 j * 24#64 = BitVec.ofNat 64 (24 * j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

theorem use_step54 {nds : List (List Node)} {i eb ub M : Nat} {es : List PEnt} {out : List Nat} {s0 s : MachineState}
    {d r : List Nat} {j : Nat} (C : UC54 nds i eb ub M es out s0) (h : UI54 eb ub M es s0 s d) (ho : out = d ++ j :: r) :
    ∃ t n c, n ≤ 60 ∧ SafeSteps s54KgImage s n c t ∧ UI54 eb ub M es s0 t (d ++ [j]) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hV : VM_LO = 0xf80000 := rfl
  have hES : aES = 0x130000 := rfl
  have hE : S54_ENT_HI = 0x58c000 := rfl
  have hTL : S54_TAB_LO = 0x5b8000 := rfl
  have hTH : S54_TAB_HI = 0xddf000 := rfl
  have c1 := C.e8; have c2 := C.eb0; have c3 := C.ebR; have c4 := C.u8; have c5 := C.ub0; have c6 := C.ubR
  have c7 := C.len
  have hlen : d.length < out.length := by rw [ho]; simp
  have hl9 := C.olen
  have hj : j < es.length := C.lt j (by rw [ho]; simp)
  have : Decidable (Twin es j) := Classical.propDecidable _
  have hnd : j ∉ d := fun hd => by
    have := C.nodup
    rw [ho, List.nodup_append] at this
    exact this.2.2 j hd j List.mem_cons_self rfl
  have far : ∀ x, x < MEMORY_BYTES → x < 0x190000 → s.getMem (BitVec.ofNat 64 x) = s0.getMem (BitVec.ofNat 64 x) := fun x hx h' =>
    bOut h.fr hx (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)
  have k : ∀ r ∉ [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30], s.getReg r = s0.getReg r := h.regs
  have w10 : s.getMem (s.getReg .x11) = BitVec.ofNat 64 j := by
    rw [h.x11, far _ (by omega) (by omega), C.arr d.length hlen]
    congr 1
    simp only [ho]; rw [List.getElem_append_right le_rfl]; simp
  have ew : s.getReg .x13 + s.getMem (s.getReg .x11) * s.getReg .x18 = BitVec.ofNat 64 (eb + 24 * j) := by
    rw [w10, k _ (by decide), k _ (by decide), C.x13, C.env.s2, w24, ad8]
  -- ms 240
  obtain ⟨s1, t1, p1, k1, m1⟩ := qF s h.pc
  rw [h.x11, k .x12 (by decide), C.x12, tn (by omega), tn (by omega), if_neg (by omega)] at p1
  -- ms 241
  obtain ⟨s2, t2, p2, a10, a11, g2, m2⟩ := qG s1 p1 (by rw [k1, h.x11]; exact ok_lo (by omega) (by omega))
    (by rw [k1, k1, k1, m1, ew, tn (by omega)]; omega)
    (by rw [k1, k1, k1, m1, ew, ad8]; exact ok_sub_lo (by omega) (by omega))
  simp only [k1, m1, ew, ad8] at p2 a10 a11
  rw [w10] at a10
  rw [h.x11, ad8] at a11
  have M2 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have K2 : RegsPreserved [.x5, .x10, .x11] s s2 := fun r hr => (g2 r hr).trans (k1 r)
  have X11 : s2.getReg .x11 = BitVec.ofNat 64 (aES + 8 * (d ++ [j]).length) := by
    rw [a11]; congr 1; simp; ring
  have ef : ∀ f x, fld f s2 eb x = fld f s eb x := fun f x => by unfold fld Sr.lw; rw [M2]
  have regs2 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30] s0 s2 :=
    h.regs.trans K2 (fun _ h => h) (by decide)
  have tw := h.us j hj hnd
  unfold fld Sr.lw at tw
  by_cases c : Twin es j
  · -- a twin: nothing to do
    rw [if_pos (fun e => tw.mp e c)] at p2
    refine ⟨s2, 7, _, by omega, t1.trans t2, p2, X11, regs2, EntsAt.congr (fun a _ _ => M2 _) h.ents,
      fun x hx hn => ?_, ?_, fun x hx => (ef 32 x).trans (h.f32 x hx), fun a ha => (M2 a).trans (h.fr a ha)⟩
    · rw [ef]; exact h.us x hx fun h' => hn (List.mem_append_left _ h')
    · rw [blone_snoc d hj, if_pos c]
      exact fun x hx => ⟨(M2 _).trans (h.bk x hx).1, Chain.congr (fun k _ => ef 48 k) (h.bk x hx).2⟩
  · -- ms_link
    rw [if_neg (not_not.mpr (tw.mpr c))] at p2
    obtain ⟨s3, t3, p3, ra3, g3, m3⟩ := bcall (k := 247) (w := 0x348000ef#32) (off := 840#21) (tgt := S54_PC_ms_link)
      (by decide) (by decide) rfl (by decide) s2 p2
    have M3 : ∀ a, s3.getMem a = s.getMem a := fun a => (m3 a).trans (M2 a)
    have k3 : ∀ r ∉ [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30], s3.getReg r = s0.getReg r :=
      (regs2.trans g3 (fun _ h => h) (by decide) : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30] s0 s3)
    have ld : ∀ x ∈ loneP es d, x ∈ d := fun x hx => List.mem_of_mem_filter hx
    obtain ⟨kk, hkk, q31, q31a, q31b⟩ := C.k31
    rw [← k3 .x31 (by decide)] at q31 q31a q31b
    have ub_ok := s54_ub_ok nds C.nd
    have r5 := rowW54 C.env (k := 5) (by have := C.nd.1; omega) C.nd.2 (by omega)
    have v5 := row_ok (nds := nds) (k := 5) (by have := C.nd.1; omega) C.nd.2 (by omega)
    have rb := rowB nds (i := i) (by have := C.nd.1; omega) C.nd.2
    rw [← bOut h.fr (by omega) (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩),
      ← M3] at r5
    rw [← ad8, ← C.at_.2, ← k3 .x9 (by decide)] at r5 v5
    obtain ⟨s4, n4, c4, hn4, t4, p4, en4, bk4, f4, f4', g4, o4⟩ := link_m (s := s3) (i := i) (j := j) (f := 48) (eb := eb)
      (B := ub) (m := M) (k := kk) (sh := s54Sh i) (es := es) (L := loneP es d) p3 (by have : i < 824 := C.nd.2; omega) (Or.inr rfl)
      C.m1 C.m20 hkk (by have := (s54_nodeRow C.nd).1.sh_hi; exact this)
      ((k3 _ (by decide)).trans C.at_.1) ((k3 _ (by decide)).trans C.env.s2) ((g3 _ (by decide)).trans a10)
      ((k3 _ (by decide)).trans C.x13) ((k3 _ (by decide)).trans C.x14) q31 q31a q31b
      (by rw [r5]; unfold s54Sh s54N; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) v5 (by rw [k3 _ (by decide)]; exact C.hB) C.e8 (by omega) C.u8 (by omega) (Or.inl (by omega)) C.len
      (EntsAt.congr (fun a _ _ => M3 _) h.ents) hj (fun x hx => C.lt x (by rw [ho]; exact List.mem_append_left _ (ld x hx)))
      ((C.nodup.sublist (by rw [ho]; exact List.sublist_append_left _ _)).filter _) (fun hx => hnd (ld j hx))
      (by unfold fld Sr.lw; rw [M3]; exact tw.mpr c)
      (fun x hx => ⟨(M3 _).trans (h.bk x hx).1, Chain.congr (fun k _ => by unfold fld Sr.lw; rw [M3]) (h.bk x hx).2⟩)
    rw [ra3] at p4
    obtain ⟨s5, t5, p5, k5, m5⟩ := qH s4 p4
    have ef5 : ∀ f x, fld f s5 eb x = fld f s4 eb x := fun f x => by unfold fld Sr.lw; rw [m5]
    have ef3 : ∀ f x, fld f s3 eb x = fld f s eb x := fun f x => by unfold fld Sr.lw; rw [M3]
    refine ⟨s5, 1 + 6 + 1 + n4 + 1, _, by omega, (((t1.trans t2).trans t3).trans t4).trans t5, p5, ?_, fun r hr => ?_,
      EntsAt.congr (fun a _ _ => m5 _) en4, fun x hx hn => ?_, ?_, fun x hx => ?_, fun a ha => ?_⟩
    · rw [k5, g4 _ (by decide), g3 _ (by decide)]; exact X11
    · rw [k5, g4 r (fun h => hr ((by decide : ∀ x ∈ [Reg.x5, .x6, .x7, .x10, .x28, .x29, .x30],
        x ∈ [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30]) r h)), k3 r hr]
    · rw [ef5, f4' x hx (fun h' => hn (List.mem_append_left _ (ld x h'))), ef3]
      exact h.us x hx fun h' => hn (List.mem_append_left _ h')
    · rw [blone_snoc d hj, if_neg c]
      exact fun x hx => ⟨(m5 _).trans (bk4 x hx).1, Chain.congr (fun k _ => ef5 48 k) (bk4 x hx).2⟩
    · rw [ef5, f4 32 (Or.inl rfl) (by decide) x hx, ef3]; exact h.f32 x hx
    · rw [m5, o4 a ha, M3]; exact h.fr a ha

theorem use_loop54 {nds : List (List Node)} {i eb ub M : Nat} {es : List PEnt} {out : List Nat} {s0 : MachineState}
    (C : UC54 nds i eb ub M es out s0) :
    ∀ (r d : List Nat) (s : MachineState), UI54 eb ub M es s0 s d → out = d ++ r →
      ∃ t n c, n ≤ 60 * r.length ∧ SafeSteps s54KgImage s n c t ∧ UI54 eb ub M es s0 t out
  | [], d, s, h, ho => by
    obtain rfl : out = d := by simpa using ho
    exact ⟨s, 0, 0, le_rfl, SafeSteps.refl s, h⟩
  | j :: r, d, s, h, ho => by
    obtain ⟨t, n, c, hn, r1, h1⟩ := use_step54 C h ho
    obtain ⟨u, n', c', hn', r2, h2⟩ := use_loop54 C r (d ++ [j]) t h1 (by rw [ho]; simp)
    exact ⟨u, n + n', c + c', by rw [List.length_cons]; omega, r1.trans r2, h2⟩

/-! ### `m2_lists`: the number of usable buckets (ms 219–226) -/

theorem and1_iff (i : Nat) (hi : i < 2 ^ 64) : BitVec.ofNat 64 i &&& 1#64 = 0#64 ↔ i % 2 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and, bv_ofNat_toNat_of_lt hi, show (1#64 : Word).toNat = 1 from rfl,
    Nat.and_one_is_mod]; simp

theorem pow64_mod : ∀ d < 8, 2 ^ 64 % mMod 3 d = if mMod 3 d = 36 then 16 else 0 := by decide

theorem w_ne6 (nds : List (List Node)) {d j : Nat} (hj : j ≠ 6) : (s54T nds).w d j = s54W d j := by
  show (if d = 9 ∧ j = 6 then _ else s54W d j) = _
  rw [if_neg (by omega)]

theorem zw54_pos (i : Nat) (nds : List (List Node)) (hi : (s54T nds).Nd i) :
    1 ≤ zw54 i ∧ zw54 i ≤ s54Alloc i ∧ zw54 i ≤ 2 ^ 20 := by
  obtain ⟨a, b, -, c, -⟩ := s54_mod_ok nds hi
  unfold zw54; split_ifs
  · refine ⟨le_rfl, ?_, by decide⟩; unfold s54Alloc; exact Nat.one_le_two_pow
  · exact ⟨a, b, c⟩

theorem mask54 {nds : List (List Node)} {s : MachineState} {i : Nat} (e : SEnv nds s) (hi : (s54T nds).Nd i)
    (hA : AtN (s54T nds) s i) (hpc : s.pc = ad MB 219) :
    ∃ t n c, n ≤ 8 ∧ SafeSteps s54KgImage s n c t ∧ t.pc = ad MB 227 ∧ t.getReg .x7 = BitVec.ofNat 64 (zw54 i - 1) ∧
      (∃ k < zw54 i, (t.getReg .x31 = 0#64 ∨ t.getReg .x31 = BitVec.ofNat 64 (zw54 i + k * 2 ^ 32)) ∧
        (t.getReg .x31 = 0#64 → zw54 i = 1) ∧ (t.getReg .x31 ≠ 0#64 → k = 2 ^ 64 % zw54 i)) ∧
      RegsPreserved [.x7, .x28, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have i2 : 2 ≤ i ∧ i < 824 := hi
  obtain ⟨s1, t1, p1, a7, a31, g1, m1⟩ := qA s hpc
  rw [hA.1] at p1
  have done : ∀ (t : MachineState) n c, n ≤ 8 → SafeSteps s54KgImage s n c t → t.pc = ad MB 227 → zw54 i = 1 →
      t.getReg .x7 = 0#64 → t.getReg .x31 = 0#64 → RegsPreserved [.x7, .x28, .x31] s t → (∀ a, t.getMem a = s.getMem a) → _ :=
    fun t n c hn r p hz x7 x31 g m => (⟨t, n, c, hn, r, p, by rw [x7, hz], ⟨0, by omega, Or.inl x31, fun _ => hz,
      fun h => absurd x31 h⟩, g, m⟩ : ∃ t n c, n ≤ 8 ∧ SafeSteps s54KgImage s n c t ∧ t.pc = ad MB 227 ∧
        t.getReg .x7 = BitVec.ofNat 64 (zw54 i - 1) ∧
        (∃ k < zw54 i, (t.getReg .x31 = 0#64 ∨ t.getReg .x31 = BitVec.ofNat 64 (zw54 i + k * 2 ^ 32)) ∧
          (t.getReg .x31 = 0#64 → zw54 i = 1) ∧ (t.getReg .x31 ≠ 0#64 → k = 2 ^ 64 % zw54 i)) ∧
        RegsPreserved [.x7, .x28, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a)
  by_cases ce : i % 2 = 0
  · rw [if_pos ((and1_iff i (by omega)).mpr ce)] at p1
    exact done s1 4 4 (by omega) t1 p1 (by unfold zw54; rw [if_pos ce]) a7 a31 g1 m1
  · rw [if_neg (fun h => ce ((and1_iff i (by omega)).mp h))] at p1
    obtain ⟨s2, t2, p2, k2, m2⟩ := qB s1 p1
    rw [g1 _ (by decide), g1 _ (by decide), hA.1, e.s7, bv_ofNat_toNat_of_lt (by omega)] at p2
    rw [show (206#64 : Word).toNat = 206 from rfl] at p2
    have g12 : RegsPreserved [.x7, .x28, .x31] s s2 := fun r hr => (k2 r).trans (g1 r hr)
    have m12 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
    by_cases cb : 206 ≤ i
    · rw [if_pos (by omega)] at p2
      exact done s2 5 5 (by omega) (t1.trans t2) p2 (by unfold zw54 s54Mod; rw [if_neg ce, if_neg (by omega)])
        ((k2 _).trans a7) ((k2 _).trans a31) g12 m12
    · rw [if_neg (by omega)] at p2
      have x9 : s2.getReg .x9 = BitVec.ofNat 64 ((s54T nds).row i) := (g12 _ (by decide)).trans hA.2
      have r3 := rowW54 e (k := 3) (by omega) i2.2 (by omega)
      have v3 := row_ok (nds := nds) (k := 3) (by omega) i2.2 (by omega)
      have rb := rowB nds (i := i) (by omega) i2.2
      rw [← ad8, ← x9] at r3 v3
      rw [← m12] at r3
      have hal : (s2.getReg .x9).toNat % 8 = 0 := by
        rw [x9, tn (by omega)]; unfold Tab.row; simp only [s54T, KG_SP69]; omega
      obtain ⟨s3, t3, p3, a7', a31', g3, m3⟩ := qC s2 p2 hal v3 (by
        rw [x9, ad8]
        have hr : (BitVec.ofNat 64 ((s54T nds).row i + 24)).toNat = (s54T nds).row i + 24 := tn (by omega)
        have hrow : (s54T nds).row i = 16776496 + 64 * i.log2 := rfl
        refine safeAccessValid_of_nat _ _ (by rw [hr]; omega) (by rw [hr, hrow]; omega) ?_
        unfold SafeWord; rw [hr]; right; unfold VM_HI; simp only [S54_TAB_HI] at rb; omega)
      obtain ⟨hm1, -, -, hm20, hw3⟩ := s54_mod_ok nds hi
      have w3 := hw3 (by omega)
      rw [w_ne6 nds (by decide)] at w3
      have hz : zw54 i = s54Mod i := by unfold zw54; rw [if_neg ce]
      have hlog : i.log2 < 8 := (Nat.log2_lt (by omega)).mpr (by omega)
      have hp := pow64_mod i.log2 hlog
      have hmm : s54Mod i = mMod 3 i.log2 := by unfold s54Mod; rw [if_pos (by omega)]
      rw [← hmm] at hp
      rw [r3, w3] at a7' a31'
      refine ⟨s3, 4 + 1 + 3, _, le_rfl, (t1.trans t2).trans t3, p3, ?_, ⟨if s54Mod i = 36 then 16 else 0, ?_, Or.inr ?_,
        fun h => ?_, fun _ => ?_⟩, g12.trans g3 (fun _ h => h) (by decide), fun a => (m3 a).trans (m12 a)⟩
      · rw [a7', hz, bv_ofNat_toNat_of_lt (by split_ifs <;> omega)]
        rw [show (s54Mod i + if s54Mod i = 36 then 16 * 2 ^ 32 else 0) % 2 ^ 32 = s54Mod i by split_ifs <;> omega]
        rw [show s54Mod i = (s54Mod i - 1) + 1 by omega, wk_sub_one54]; congr 1
      · rw [hz]; split_ifs with h <;> omega
      · rw [a31', hz]; congr 1; split_ifs <;> omega
      · rw [a31'] at h
        have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by split_ifs <;> omega)] at this
        simp at this; omega
      · rw [hz, hp]

/-! ### The tail of a node: `m2_tw` to `m2_next` (ms 217 → 249) -/

theorem SEnv.frameB {nds : List (List Node)} {s t : MachineState} (h : SEnv nds s)
    (hr : ∀ r ∈ envRegs, t.getReg r = s.getReg r)
    (hm : ∀ a, a < MEMORY_BYTES → (0x1000 ≤ a ∧ a < 0x1040 ∨ 0x70000 ≤ a ∧ a < 511488 ∧ a % 128 ≠ 0 ∨ 0xfffd30 ≤ a) →
      t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) : SEnv nds t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  refine ⟨(hr _ (by decide)).trans h.sp, (hr _ (by decide)).trans h.gp, (hr _ (by decide)).trans h.s2,
   (hr _ (by decide)).trans h.s3, (hr _ (by decide)).trans h.s4, (hr _ (by decide)).trans h.s5,
   (hr _ (by decide)).trans h.s6, (hr _ (by decide)).trans h.s7, fun i hi => ?_,
   TipStaged128.frame h.stg fun a a1 a2 a3 => hm a (by omega) (Or.inr (Or.inl ⟨a1, a2, a3⟩)),
   (hm 0x1008 (by omega) (Or.inl ⟨by omega, by omega⟩)).trans h.z8,
   (hm 0x1030 (by omega) (Or.inl ⟨by omega, by omega⟩)).trans h.z48,
   (hm 0x1038 (by omega) (Or.inl ⟨by omega, by omega⟩)).trans h.z56⟩
  have := h.tab i hi
  rw [show (0xfffd30#64 : Word) = BitVec.ofNat 64 0xfffd30 from rfl, ad8] at this ⊢
  rw [hm _ (by omega) (Or.inr (Or.inr (by omega)))]; exact this

theorem shl3 (n : Nat) (h : n < 2 ^ 60) : BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq]
  omega

set_option maxHeartbeats 1600000 in
theorem tail_spec54 {nds : List (List Node)} {i rd nF : Nat} {es : List PEnt} {out : List Nat} {s : MachineState}
    (hE : SEnv nds s) (hi : (s54T nds).Nd i) (hpc : s.pc = ad MB 217) (hA : AtN (s54T nds) s i) (hmk : MarkZ s)
    (r25 : s.getReg .x25 = BitVec.ofNat 64 es.length) (r26 : s.getReg .x26 = BitVec.ofNat 64 out.length)
    (hN : S54NodeL (s54T nds) s i rd es) (hnF : s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 nF)
    (h1 : rd ≤ nF) (h2 : nF ≤ es.length) (harr : Arr s aES out) (h92 : out.length ≤ 11264)
    (hlt : ∀ j ∈ out, j < es.length) (hnd : out.Nodup) :
    ∃ t n c, n ≤ tail54 es.length out.length (zw54 i) ∧ SafeSteps s54KgImage s n c t ∧
      S54PostB nds i (· = i) s t rd es nF (loneP es out) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hV : VM_LO = 0xf80000 := rfl
  have hVH : VM_HI = 0xfc0000 := rfl
  have hES : aES = 0x130000 := rfl
  have hEH : S54_ENT_HI = 0x58c000 := rfl
  have hTL : S54_TAB_LO = 0x5b8000 := rfl
  have hTH : S54_TAB_HI = 0xddf000 := rfl
  have hSP : S54_SP_F = 0xfffca0 := rfl
  have hSA : MS_SA = 0x146000 := rfl
  have hSB : MS_SB = 0x58c000 := rfl
  have i2 : 2 ≤ i ∧ i < 824 := hi
  obtain ⟨eF, e8, e0, eB⟩ := s54_eb_ok nds hi
  obtain ⟨uF, u8, u0, uB⟩ := s54_ub_ok nds hi
  obtain ⟨rm1, -, -, -⟩ := s54_room_le nds hi
  obtain ⟨z1, zA, z20⟩ := zw54_pos i nds hi
  have hr := hN.room
  have rb := rowB nds (i := i) (by omega) i2.2
  have hrow : (s54T nds).row i = 16776496 + 64 * i.log2 := rfl
  have hl : i.log2 < 10 := (Nat.log2_lt (by omega)).mpr (by omega)
  have hsa : Tab.sa i = 0x110000 + 32 * i := rfl
  rw [w_ne6 nds (by decide), w_ne6 nds (by decide)] at eF
  rw [w_ne6 nds (by decide)] at uF
  -- ms_twins
  obtain ⟨s1, t1, p1, ra1, g1, m1⟩ := bcall (k := 217) (w := 0x478000ef#32) (off := 1144#21) (tgt := S54_PC_ms_twins)
    (by decide) (by decide) rfl (by decide) s hpc
  have x9 : s1.getReg .x9 = BitVec.ofNat 64 ((s54T nds).row i) := (g1 _ (by decide)).trans hA.2
  have x8 : s1.getReg .x8 = BitVec.ofNat 64 i := (g1 _ (by decide)).trans hA.1
  have x2 : s1.getReg .x2 + 120#64 = BitVec.ofNat 64 (S54_SP_F + 120) := by rw [g1 _ (by decide), hE.sp, ← ad8]
  have w0 : s.getMem (BitVec.ofNat 64 ((s54T nds).row i)) = s54W i.log2 0 := rowW54 hE (k := 0) (by omega) i2.2 (by omega)
  have w1 : s.getMem (BitVec.ofNat 64 ((s54T nds).row i + 8)) = s54W i.log2 1 := rowW54 hE (k := 1) (by omega) i2.2 (by omega)
  have ebx : s1.getMem (s1.getReg .x9 + 8#64) * s1.getReg .x8 + s1.getMem (s1.getReg .x9) =
      BitVec.ofNat 64 ((s54T nds).eb i) := by
    rw [x9, x8, m1, m1, ad8, w0, w1, eF]
  have okr : ∀ k < 8, safeAccessValid (BitVec.ofNat 64 ((s54T nds).row i + 8 * k)) 8 = true := fun k hk =>
    row_ok (by omega) i2.2 hk
  obtain ⟨s2, kT, cT, hkT, -, t2, p2, -, w2, g2, o2⟩ := s54_ms_twins_safe s1 p1 ((s54T nds).eb i) es.length (by omega)
    (by rw [x2]; exact ok_hi (by omega) (by omega) (by omega)) (by rw [x2, tn (by omega)]; omega)
    (by rw [x9]; exact okr 0 (by omega)) (by rw [x9, ad8]; exact okr 1 (by omega))
    (by rw [x9, x2]; exact ne' (by omega) (by omega) (by omega))
    (by rw [x9, x2, ad8]; exact ne' (by omega) (by omega) (by omega)) ebx ((g1 _ (by decide)).trans r25)
    (Tw.Geo.mk (by decide) (by decide) e8 (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inr (by omega)))
  rw [ra1] at p2
  rw [x2, tn (by omega)] at o2
  simp only [m1] at w2
  have G2 : RegsPreserved (.x1 :: leafClob) s s2 := fun r hr => (g2 r (fun h => hr (List.mem_cons_of_mem _ h))).trans
    (g1 r (fun h => hr (by rw [List.mem_singleton.mp h]; exact List.mem_cons_self)))
  -- the last words of the entries
  have lws : ∀ j < es.length, Sr.lw s2 ((s54T nds).eb i) j % 2 ^ 48 = Sr.lw s ((s54T nds).eb i) j % 2 ^ 48 ∧
      (fld 48 s2 ((s54T nds).eb i) j = 0 ↔ ¬ Twin es j) := fun j hj => by
    have h3 := (w2 j hj).2.2
    have hu := hN.us j hj
    have hlt := (s.getMem (BitVec.ofNat 64 ((s54T nds).eb i + 24 * j + 16))).isLt
    have hd : Dup (keyAt s1 ((s54T nds).eb i)) es.length j ↔ Twin es j := bdup_iff (EntsAt.congr (fun a _ _ => m1 _) hN.ents) hj
    unfold fld Sr.lw at hu ⊢
    rw [h3]
    by_cases c : Twin es j
    · rw [if_pos (hd.mpr c), BitVec.toNat_or, show Tw.tbit.toNat = 2 ^ 48 from rfl, bor48 (by rcases hu with h | h <;> omega)]
      refine ⟨by omega, ⟨fun h => by omega, fun h => absurd c h⟩⟩
    · rw [if_neg (fun h => c (hd.mp h))]
      refine ⟨rfl, fun _ => c, fun _ => ?_⟩
      rcases hu with h | h
      · exact h
      · exact absurd h.2 c
  have ents2 : EntsAt s2 ((s54T nds).eb i) es := fun j hj => by
    obtain ⟨⟨a0, a1, a2⟩, a3, a4⟩ := hN.ents j hj
    exact ⟨⟨(w2 j hj).1.trans a0, (w2 j hj).2.1.trans a1, a2⟩, by have := (lws j hj).1; unfold Sr.lw at this a3 ⊢; omega, a4⟩
  -- writes so far
  have O2 : ∀ a, a < MEMORY_BYTES → (a < S54_SP_F + 120 ∨ S54_SP_F + 128 ≤ a) → (a < 0x146000 ∨ 0x146000 + 8 * es.length ≤ a) →
      (a < 0x58c000 ∨ 0x58c000 + 8 * es.length ≤ a) → (a < (s54T nds).eb i ∨ (s54T nds).eb i + 24 * es.length ≤ a) →
      s2.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha b1 b2 b3 b4 => by
    rw [bOut o2 ha (by simp only [List.forall_mem_cons, hSA, hSB]; exact ⟨b1, b2, b3, b4, fun _ h => absurd h List.not_mem_nil⟩), m1]
  -- ms_base
  obtain ⟨s3, t3, p3, ra3, g3, m3⟩ := bcall (k := 218) (w := 0x28c000ef#32) (off := 652#21) (tgt := S54_PC_ms_base)
    (by decide) (by decide) rfl (by decide) s2 p2
  have x9' : s3.getReg .x9 = BitVec.ofNat 64 ((s54T nds).row i) := (g3 _ (by decide)).trans ((G2 _ (by decide)).trans hA.2)
  have rowS3 : ∀ k < 8, s3.getMem (BitVec.ofNat 64 ((s54T nds).row i + 8 * k)) = s.getMem (BitVec.ofNat 64 ((s54T nds).row i + 8 * k)) :=
    fun k hk => (m3 _).trans (O2 _ (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨s4, t4, p4, x13, g4, m4⟩ := s54_ms_base_safe s3 p3 (by rw [x9']; exact okr 0 (by omega))
    (by rw [x9', ad8]; exact okr 1 (by omega))
  rw [ra3] at p4
  rw [x9', ad8, show (s54T nds).row i + 8 = (s54T nds).row i + 8 * 1 from rfl, rowS3 1 (by omega),
    show BitVec.ofNat 64 ((s54T nds).row i) = BitVec.ofNat 64 ((s54T nds).row i + 8 * 0) from rfl, rowS3 0 (by omega),
    (g3 _ (by decide)).trans ((G2 _ (by decide)).trans hA.1)] at x13
  have x13' : s4.getReg .x13 = BitVec.ofNat 64 ((s54T nds).eb i) := by rw [x13, ← eF, ← w0, ← w1]; rfl
  have G4 : RegsPreserved (.x1 :: leafClob) s s4 := (G2.trans g3 (fun _ h => h) (by decide)).trans g4 (fun _ h => h) (by decide)
  have M4 : ∀ a, s4.getMem a = s2.getMem a := fun a => (m4 a).trans (m3 a)
  have E4 : SEnv nds s4 := hE.frameB (fun r hr => G4 r (by revert r; decide)) fun a ha h => by
    rw [M4, O2 a ha (by omega) (by omega) (by omega) (by omega)]
  have A4 : AtN (s54T nds) s4 i := ⟨(G4 _ (by decide)).trans hA.1, (G4 _ (by decide)).trans hA.2⟩
  -- the buckets
  obtain ⟨s5, n5, c5, hn5, t5, p5, x7, ⟨kk, hkk, q31⟩, g5, m5⟩ := mask54 E4 hi A4 p4
  have rowS5 : ∀ k < 8, s5.getMem (BitVec.ofNat 64 ((s54T nds).row i + 8 * k)) = s.getMem (BitVec.ofNat 64 ((s54T nds).row i + 8 * k)) :=
    fun k hk => by rw [m5, m4]; exact rowS3 k hk
  have x9'' : s5.getReg .x9 = BitVec.ofNat 64 ((s54T nds).row i) := (g5 _ (by decide)).trans A4.2
  obtain ⟨s6, t6, p6, y5, y6, y15, g6, m6⟩ := qD s5 p5 (by rw [x9'', ad8]; exact okr 5 (by omega))
    (by rw [x9'', ad8]; exact okr 7 (by omega))
  have r5 := rowW54 hE (k := 5) (by omega) i2.2 (by omega)
  have r7 := rowW54 hE (k := 7) (by omega) i2.2 (by omega)
  rw [← rowS5 5 (by omega)] at r5
  rw [← rowS5 7 (by omega)] at r7
  have sh5 : (s54W i.log2 5).toNat % 64 = s54Sh i := Nat.mod_eq_of_lt (s54_nodeRow hi).1.sh_hi
  have eub : s5.getReg .x8 <<< ((s5.getMem (s5.getReg .x9 + 40#64)).toNat % 64) + s5.getMem (s5.getReg .x9 + 56#64) =
      BitVec.ofNat 64 ((s54T nds).ub i) := by
    rw [x9'', ad8, ad8, show (40 : Nat) = 8 * 5 from rfl, show (56 : Nat) = 8 * 7 from rfl, r5, r7, sh5,
      (g5 _ (by decide)).trans A4.1, ← uF]
  rw [eub] at y5 y6
  rw [x7, shl3 _ (by omega), ad8] at y6
  rw [x9'', ad8, show (56 : Nat) = 8 * 7 from rfl, r7] at y15
  obtain ⟨s7, t7, p7, g7, z7, o7⟩ := zloop (zw54 i) s6 ((s54T nds).ub i) p6 y5
    (by rw [y6]; congr 1; omega) u8 z1 (by omega)
  obtain ⟨s8, t8, p8, y11, y12, y14, g8, m8⟩ := qE s7 p7
  have G8 : RegsPreserved (.x1 :: leafClob) s s8 :=
    (((G4.trans g5 (fun _ h => h) (by decide)).trans g6 (fun _ h => h) (by decide)).trans g7 (fun _ h => h) (by decide)).trans
      g8 (fun _ h => h) (by decide)
  have O8 : ∀ a, a < MEMORY_BYTES → (a < (s54T nds).ub i ∨ (s54T nds).ub i + 8 * zw54 i ≤ a) →
      s8.getMem (BitVec.ofNat 64 a) = s2.getMem (BitVec.ofNat 64 a) := fun a ha h => by
    rw [m8, bOut o7 ha (by simp only [List.forall_mem_cons]; exact ⟨h, fun _ h => absurd h List.not_mem_nil⟩), m6, m5, M4]
  have E8 : SEnv nds s8 := E4.frameB (fun r hr => by rw [G8 r (by revert r; decide), G4 r (by revert r; decide)])
    fun a ha h => by rw [O8 a ha (by omega), M4]
  have C : UC54 nds i ((s54T nds).eb i) ((s54T nds).ub i) (zw54 i) es out s8 := by
    refine ⟨E8, hi, ⟨(G8 _ (by decide)).trans hA.1, (G8 _ (by decide)).trans hA.2⟩, e8, e0, by omega, u8, u0, by omega,
      z1, z20, by omega, fun j hj => ?_, h92, hlt, hnd, ?_, ?_, y14, ?_, ⟨kk, hkk, ?_⟩⟩
    · rw [O8 _ (by omega) (by omega), O2 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact harr j hj
    · rw [y12, g7 _ (by decide), g6 _ (by decide), g5 _ (by decide), G4 _ (by decide), r26, shl3 _ (by omega), BitVec.add_comm, ad8]
    · rw [g8 _ (by decide), g7 _ (by decide), g6 _ (by decide), g5 _ (by decide)]; exact x13'
    · rw [g8 _ (by decide), g7 _ (by decide), y15, ← uF]
    · rw [g8 _ (by decide), g7 _ (by decide), g6 _ (by decide)]; exact q31
  have I0 : UI54 ((s54T nds).eb i) ((s54T nds).ub i) (zw54 i) es s8 s8 [] := by
    refine ⟨p8, by rw [y11]; rfl, fun _ _ => rfl, fun j hj => ?_, fun j hj _ => ?_, fun x hx => ⟨?_, trivial⟩,
      fun _ _ => rfl, fun _ _ => rfl⟩
    · obtain ⟨⟨a0, a1, a2⟩, a3, a4⟩ := ents2 j hj
      refine ⟨⟨(O8 _ (by omega) (by omega)).trans a0, (O8 _ (by omega) (by omega)).trans a1, a2⟩, ?_, a4⟩
      unfold Sr.lw; rw [O8 _ (by omega) (by omega)]; exact a3
    · unfold fld Sr.lw; rw [O8 _ (by omega) (by omega)]; exact (lws j hj).2
    · rw [m8, z7 x hx]; simp [loneP, inResidue, hd1]
  obtain ⟨s9, n9, c9, hn9, t9, I9⟩ := use_loop54 C out [] s8 I0 rfl
  obtain ⟨t, t10, p10, k10, m10⟩ := qF s9 I9.pc
  rw [I9.x11, I9.regs .x12 (by decide), C.x12, if_pos (lt_irrefl _)] at p10
  have GT : RegsPreserved (.x1 :: leafClob) s t := fun r hr => by
    rw [k10, I9.regs r (fun h => hr ((by decide : ∀ x ∈ [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30],
      x ∈ Reg.x1 :: leafClob) r h)), G8 r hr]
  have keepW : ∀ a : Word, (a.toNat < S54_SP_F + 120 ∨ S54_SP_F + 128 ≤ a.toNat) →
      (a.toNat < 0x146000 ∨ 0x146000 + 8 * es.length ≤ a.toNat) → (a.toNat < 0x58c000 ∨ 0x58c000 + 8 * es.length ≤ a.toNat) →
      (a.toNat < (s54T nds).eb i ∨ (s54T nds).eb i + 24 * es.length ≤ a.toNat) →
      (a.toNat < (s54T nds).ub i ∨ (s54T nds).ub i + 8 * zw54 i ≤ a.toNat) → t.getMem a = s.getMem a := fun a b1 b2 b3 b4 b5 => by
    rw [m10, I9.fr a (by simp only [List.forall_mem_cons]; exact ⟨b5, b4, fun _ h => absurd h List.not_mem_nil⟩), m8,
      o7 a (by simp only [List.forall_mem_cons]; exact ⟨b5, fun _ h => absurd h List.not_mem_nil⟩), m6, m5, M4,
      o2 a (by simp only [List.forall_mem_cons, hSA, hSB]; exact ⟨b1, b2, b3, b4, fun _ h => absurd h List.not_mem_nil⟩), m1]
  have keepT : ∀ a, a < MEMORY_BYTES → (a < S54_SP_F + 120 ∨ S54_SP_F + 128 ≤ a) →
      (a < 0x146000 ∨ 0x146000 + 8 * es.length ≤ a) → (a < 0x58c000 ∨ 0x58c000 + 8 * es.length ≤ a) →
      (a < (s54T nds).eb i ∨ (s54T nds).eb i + 24 * es.length ≤ a) →
      (a < (s54T nds).ub i ∨ (s54T nds).ub i + 8 * zw54 i ≤ a) →
      t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha b1 b2 b3 b4 b5 =>
    keepW _ (by rw [tn ha.le]; exact b1) (by rw [tn ha.le]; exact b2) (by rw [tn ha.le]; exact b3) (by rw [tn ha.le]; exact b4)
      (by rw [tn ha.le]; exact b5)
  have f32T : ∀ j < es.length, fld 32 t ((s54T nds).eb i) j = fld 32 s ((s54T nds).eb i) j := fun j hj => by
    have e1 : fld 32 t ((s54T nds).eb i) j = fld 32 s9 ((s54T nds).eb i) j := by unfold fld Sr.lw; rw [m10]
    have e2 : fld 32 s8 ((s54T nds).eb i) j = fld 32 s2 ((s54T nds).eb i) j := by
      unfold fld Sr.lw; rw [O8 _ (by omega) (by omega)]
    have := (lws j hj).1
    rw [e1, I9.f32 j hj, e2]; unfold fld Sr.lw at this ⊢; omega
  have hmk' : MarkZ t := fun j hj => by
    have hmkv : aMK = 0x124000 := rfl
    rw [keepT _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hmk j hj
  refine ⟨t, 1 + kT + 1 + 5 + n5 + 6 + 3 * zw54 i + 4 + n9 + 1, _, ?_,
    ((((((((t1.trans t2).trans t3).trans t4).trans t5).trans t6).trans t7).trans t8).trans t9).trans t10, ?_⟩
  · unfold tail54; omega
  refine ⟨hE.frameB (fun r hr => GT r (by revert r; decide)) fun a ha h => keepT a ha (by omega) (by omega) (by omega)
      (by omega) (by omega), fun r hr => GT r fun h => hr ((by decide : ∀ x ∈ Reg.x1 :: leafClob, x ∈ allClob) r h),
    fun a ha => ?_, fun a ha h3 h4 h5 h6 => ?_, p10, ⟨(GT _ (by decide)).trans hA.1, (GT _ (by decide)).trans hA.2⟩, hmk', ?_⟩
  · -- the writes are in `S54Wr`
    have a0 := ha (0x1000, 0x1060) (by simp)
    have a1 := ha (0x110000, S54_TAB_HI) (by simp)
    have a2 := ha ((s54T nds).F + 112, (s54T nds).F + 144) (by simp)
    have hF : (s54T nds).F = S54_SP_F := rfl
    rw [hF] at a2
    dsimp only at a0 a1 a2
    exact keepW a (by omega) (by omega) (by omega) (by omega) (by omega)
  · -- only node `i` changes
    have o := h6 i (by omega) (by rw [s54T_tip0]; omega) rfl
    have o1 : ¬ ((s54T nds).eb i ≤ a ∧ a < (s54T nds).eb i + 24 * (s54T nds).room i) := fun x => o (Or.inr ⟨hi, Or.inl x⟩)
    have o2 : ¬ ((s54T nds).ub i ≤ a ∧ a < (s54T nds).ub i + 8 * s54Alloc i) := fun x => o (Or.inr ⟨hi, Or.inr (Or.inr x)⟩)
    have hF : (s54T nds).F = S54_SP_F := rfl
    unfold Scr at h3; rw [hF] at h3
    exact keepT _ ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · have saT : ∀ x < 16, t.getMem (BitVec.ofNat 64 (Tab.sa i + x)) = s.getMem (BitVec.ofNat 64 (Tab.sa i + x)) :=
      fun x hx => keepT _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ⟨(saT 0 (by omega)).trans hN.cnt, (saT 8 (by omega)).trans hnF, hr, h1, h2,
      EntsAt.congr (fun a _ _ => m10 _) I9.ents, fun j hj => hlt j (List.mem_of_mem_filter hj), hnd.filter _, ?_,
      fun _ j hj hj' => (f32T j hj).trans (hN.nx j hj hj'), fun h4 x hx => ⟨?_, ?_⟩⟩
    · have bkT : S54Bkts 48 t ((s54T nds).ub i) ((s54T nds).eb i) (zw54 i) es (loneP es out) := fun x hx =>
        ⟨(m10 _).trans (I9.bk x hx).1, Chain.congr (fun k _ => by unfold fld Sr.lw; rw [m10]) (I9.bk x hx).2⟩
      unfold S54UseB
      by_cases ce : i % 2 = 0
      · rw [if_pos ce]
        have hz : zw54 i = 1 := by unfold zw54; rw [if_pos ce]
        rw [hz] at bkT
        have := bkT 0 (by decide)
        rwa [inResidue_one, Nat.mul_zero, Nat.add_zero] at this
      · rw [if_neg ce]
        have hz : zw54 i = (s54T nds).bt i := by unfold zw54; rw [if_neg ce]; rfl
        rw [hz] at bkT; exact bkT
    · have hlu := (s54_lu_ok nds hi).1 h4
      have := (s54_lb_ok nds hi).2.2
      have hb := (s54_mod_ok nds hi).2.1
      have hbt : (s54T nds).bt i = s54Mod i := rfl
      rw [hbt] at hx
      rw [keepT _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact (hN.bk x (by rw [hbt]; exact hx)).1
    · exact Chain.congr (fun k hk => f32T k (lt_of_lt_of_le (List.mem_range.mp (List.mem_of_mem_filter hk)) (h1.trans h2)))
        (hN.bk x hx).2

/-! ### A nonce node (ms 85–99) -/

shrincs_block nP := symRun {} ((CODE_ms_search.drop 85).take 3) 0x1000#64 3
shrincs_block nL := symRun {} ((CODE_ms_search.drop 88).take 1) 0x1000#64 1
shrincs_block nJ := symRun {} ((CODE_ms_search.drop 91).take 1) 0x1000#64 1
shrincs_block nS := symRun {} ((CODE_ms_search.drop 92).take 3) 0x1000#64 3
shrincs_block nW := symRun {} ((CODE_ms_search.drop 95).take 4) 0x1000#64 4
shrincs_block nX := symRun {} ((CODE_ms_search.drop 99).take 1) 0x1000#64 1

theorem pN (s : MachineState) (hpc : s.pc = ad MB 85) (hv : BOK (s.getReg .x22 + s.getReg .x8 <<< 5)) :
    ∃ t, SafeSteps s54KgImage s 3 3 t ∧ t.pc = ad MB 88 ∧ t.getReg .x24 = s.getReg .x22 + s.getReg .x8 <<< 5 ∧
      t.getReg .x25 = s.getMem (s.getReg .x22 + s.getReg .x8 <<< 5) ∧ RegsPreserved [.x5, .x24, .x25] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_safe_reloc nP rfl (CodeAt.sub codeAt_ms_search 85 3 (by decide)) s hpc ?_, ?_, (rfl), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligsSafe, nP.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact hv
  · rw [SymState.toState_pc]; dsimp only [nP.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · simp only [SymState.toState_getReg, nP.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, BitVec.add_zero]; rfl

theorem lN (s : MachineState) (hpc : s.pc = ad MB 88) :
    ∃ t, SafeSteps s54KgImage s 1 1 t ∧ t.pc = ad MB (if ¬ (s.getReg .x25).toNat < (s.getReg .x21).toNat then 92 else 89) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_safe_reloc nL rfl (CodeAt.sub codeAt_ms_search 88 1 (by decide)) s hpc (by trivial), ?_,
    fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [nL.res, E.eval, BinOp.eval, CmpOp.eval]; exact pcT (cV _ _) rfl rfl

theorem jN (s : MachineState) (hpc : s.pc = ad MB 91) :
    ∃ t, SafeSteps s54KgImage s 1 1 t ∧ t.pc = ad MB 88 ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_safe_reloc nJ rfl (CodeAt.sub codeAt_ms_search 91 1 (by decide)) s hpc (by trivial), ?_,
    fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [nJ.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem xN (s : MachineState) (hpc : s.pc = ad MB 99) :
    ∃ t, SafeSteps s54KgImage s 1 1 t ∧ t.pc = ad MB 217 ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_safe_reloc nX rfl (CodeAt.sub codeAt_ms_search 99 1 (by decide)) s hpc (by trivial), ?_,
    fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [nX.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sN (s : MachineState) (hpc : s.pc = ad MB 92) (hv : BOK (s.getReg .x24 + 8#64)) :
    ∃ t, SafeSteps s54KgImage s 3 3 t ∧ t.pc = ad MB 95 ∧ t.getReg .x5 = 1245184#64 ∧ t.getReg .x26 = 0#64 ∧
      RegsPreserved [.x5, .x26] s t ∧ ∀ a, t.getMem a = if a = s.getReg .x24 + 8#64 then s.getReg .x25 else s.getMem a := by
  refine ⟨_, symRun_safe_reloc nS rfl (CodeAt.sub codeAt_ms_search 92 3 (by decide)) s hpc ?_, ?_, (rfl), (rfl),
    SymState.regsPreserved rfl s _, fun a => ?_⟩
  · simp only [Result.obligsSafe, nS.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact hv
  · rw [SymState.toState_pc]; dsimp only [nS.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · simp only [SymState.toState_getMem, nS.res, memEval, Addr.eval, E.eval, BitVec.add_zero]
    by_cases h : a = s.getReg .x24 + 8#64 <;> simp [h]

theorem wN (s : MachineState) (hpc : s.pc = ad MB 95) (hv : BOK (s.getReg .x5)) :
    ∃ t, SafeSteps s54KgImage s 4 4 t ∧
      t.pc = ad MB (if (s.getReg .x26 + 1#64).toNat < (s.getReg .x25).toNat then 95 else 99) ∧
      t.getReg .x5 = s.getReg .x5 + 8#64 ∧ t.getReg .x26 = s.getReg .x26 + 1#64 ∧ RegsPreserved [.x5, .x26] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x5 then s.getReg .x26 else s.getMem a := by
  refine ⟨_, symRun_safe_reloc nW rfl (CodeAt.sub codeAt_ms_search 95 4 (by decide)) s hpc ?_, ?_, (rfl), (rfl),
    SymState.regsPreserved rfl s _, fun a => ?_⟩
  · simp only [Result.obligsSafe, nW.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact hv
  · rw [SymState.toState_pc]; dsimp only [nW.res, E.eval, BinOp.eval, CmpOp.eval]; exact pcT (cU _ _) rfl rfl
  · simp only [SymState.toState_getMem, nW.res, memEval, Addr.eval, E.eval, BitVec.add_zero]

/-- The list of used entries `0 … n-1` at `MS_ES` (ms 95–98). -/
theorem fillN : ∀ (m k n : Nat) (s : MachineState), m + k = n → k < n → n ≤ 11264 → s.pc = ad MB 95 →
    s.getReg .x5 = BitVec.ofNat 64 (aES + 8 * k) → s.getReg .x26 = BitVec.ofNat 64 k → s.getReg .x25 = BitVec.ofNat 64 n →
    ∃ t, SafeSteps s54KgImage s (4 * m) (4 * m) t ∧ t.pc = ad MB 99 ∧ t.getReg .x26 = BitVec.ofNat 64 n ∧
      RegsPreserved [.x5, .x26] s t ∧ (∀ j, k ≤ j → j < n → t.getMem (BitVec.ofNat 64 (aES + 8 * j)) = BitVec.ofNat 64 j) ∧
      MemEqOutside [(aES + 8 * k, aES + 8 * n)] s t
  | 0, _, _, _, h, h', _, _, _, _, _ => absurd h' (by omega)
  | m + 1, k, n, s, hm, hk, hn, hpc, h5, h26, h25 => by
    have hES : aES = 0x130000 := rfl
    have hM : MEMORY_BYTES = 2 ^ 24 := rfl
    obtain ⟨t, run, pc, x5, x26, regs, mem⟩ := wN s hpc (by rw [h5]; exact ok_lo (by omega) (by unfold VM_LO; omega))
    rw [h26, h25, ad8, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at pc
    rw [h5, ad8] at x5
    rw [h26, ad8] at x26
    have keep : ∀ x, x < MEMORY_BYTES → x ≠ aES + 8 * k → t.getMem (BitVec.ofNat 64 x) = s.getMem (BitVec.ofNat 64 x) :=
      fun x hx hne => by rw [mem, h5, if_neg (ne' (by omega) (by omega) hne)]
    have z0 : t.getMem (BitVec.ofNat 64 (aES + 8 * k)) = BitVec.ofNat 64 k := by rw [mem, h5, if_pos rfl, h26]
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · rw [if_neg (by omega)] at pc
      refine ⟨t, run, pc, by rw [x26]; congr 1; omega, regs, fun j hj hj' => ?_, fun x hx => (mem x).trans ?_⟩
      · obtain rfl : j = k := by omega
        exact z0
      rw [if_neg]
      rintro rfl
      have := hx _ List.mem_cons_self
      rw [h5, tn (by omega)] at this; dsimp only at this; omega
    · rw [if_pos (by omega)] at pc
      obtain ⟨u, run2, pc2, x26', regs2, z2, o2⟩ := fillN m (k + 1) n t (by omega) (by omega) hn pc
        (by rw [x5]; congr 1) x26 ((regs .x25 (by decide)).trans h25)
      refine ⟨u, by have := run.trans run2; rwa [show 4 + 4 * m = 4 * (m + 1) by ring] at this, pc2, x26',
        regs.trans regs2 (fun _ h => h) (fun _ h => h), fun j hj hj' => ?_, fun x hx => ?_⟩
      · rcases Nat.eq_or_lt_of_le hj with rfl | hj
        · rw [o2 _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega), z0]
        · exact z2 j hj hj'
      · have a1 := hx _ List.mem_cons_self
        dsimp only at a1
        rw [o2 x (fun r hr => by rw [List.mem_singleton.mp hr]; dsimp only; omega), mem, if_neg]
        rintro rfl; rw [h5, tn (by omega)] at a1; omega

/-! ### The query of a nonce -/

def tipW54 (i : Nat) : Nat := ((s54T []).w i.log2 6 + BitVec.ofNat 64 i <<< 16 + 18446744073709551360#64).toNat

set_option maxRecDepth 100000 in
theorem tipW54_ok : ∀ i < 824, 412 ≤ i → tipW54 i % 65536 = 256 + 3 * 4096 ∧
    tipW54 i / 65536 + (tipW54 i / 65536 - (i - 412)) = TopE.physical 3 i ∧ tipW54 i / 65536 < 2048 := by
  decide +kernel

theorem tip_q54 {nds : List (List Node)} {c : Ctx} {i k x : Nat} (hF : Fits (s54T nds) c (.tip 5) i k x)
    {n : Nat} (hn : n < 5) (a b : Node) :
    c.ask k x n a b = Scheme.Fold.wireFoldLeaf 3 0 (TopE.physical 3 i) n (nds.getD (TopE.physical 3 i) []) := by
  obtain ⟨f1, f2, -, -, f5⟩ := hF
  obtain ⟨-, l, tree, x', lf, hl, -, hx, h2, hw, hlf, -, -, hq⟩ := f5 n hn
  have e := tipW54_ok i (by change i < 2 * 412 at f2; omega) f1
  have ht : tipW54 i = 256 + l * 4096 + x' * 65536 := by
    unfold tipW54; change ((s54T nds).w i.log2 6 + _ + _).toNat = _
    rw [hw, bv_ofNat_toNat_of_lt (by omega)]
  rw [ht] at e
  obtain rfl : l = 3 := by omega
  have hx' : (256 + 3 * 4096 + x' * 65536) / 65536 = x' := by omega
  rw [hx'] at e
  have hlf' : lf = TopE.physical 3 i := by rw [hlf, ← e.2.1]; rfl
  subst hlf'
  rw [hq a b]
  unfold Scheme.Fold.wireFoldLeaf wireCircuit
  have h0 : BitVec.ofNat 64 tree = BitVec.ofNat 64 0 := h2.symm
  simp only [h0]
  rfl

/-! ### Appending a nonce entry -/

theorem inRes_app54 {m rd x : Nat} {es : List PEnt} {e : PEnt} (h : rd ≤ es.length) :
    inResidue m (es ++ [e]) (List.range rd) x = inResidue m es (List.range rd) x :=
  List.filter_congr fun k hk => by rw [List.getD_append _ _ _ _ (lt_of_lt_of_le (List.mem_range.mp hk) h)]

theorem twin_app54 {es : List PEnt} {e : PEnt} {j : Nat} (hj : j < es.length) (h : Twin es j) : Twin (es ++ [e]) j := by
  unfold Twin at *
  rw [List.getD_append _ _ _ _ hj, List.map_append, List.count_append]; omega

theorem app54 {nds : List (List Node)} {s : MachineState} {i rd : Nat} {es : List PEnt} {e : PEnt}
    (hpc : s.pc = S54_PC_ms_append) (hE : SEnv nds s) (hi : (s54T nds).Nd i) (hA : AtS (s54T nds) s i es.length)
    (hN : S54NodeL (s54T nds) s i rd es) (hlt : es.length < (s54T nds).room i)
    (r10 : s.getReg .x10 = nodeLo0 e.v) (r11 : s.getReg .x11 = nodeLo1 e.v) (hv : nodeHiBit e.v = 0)
    (r12 : s.getReg .x12 = 0#64) (l0 : e.li = 0) (l1 : e.ri = 0) :
    ∃ t, SafeSteps s54KgImage s 12 18 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ AtS (s54T nds) t i (es.length + 1) ∧
      S54NodeL (s54T nds) t i rd (es ++ [e]) ∧ RegsPreserved [.x5, .x6, .x13, .x25] s t ∧
      MemEqOutside [((s54T nds).eb i + 24 * es.length, (s54T nds).eb i + 24 * (es.length + 1)), (Tab.sa i, Tab.sa i + 8)] s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hV : VM_LO = 0xf80000 := rfl
  have hEH : S54_ENT_HI = 0x58c000 := rfl
  have hTL : S54_TAB_LO = 0x5b8000 := rfl
  have hTH : S54_TAB_HI = 0xddf000 := rfl
  obtain ⟨⟨r8, r9⟩, r24, r25⟩ := hA
  obtain ⟨eb1, e8, e0, eB⟩ := s54_eb_ok nds hi
  obtain ⟨-, l8, lL, lH⟩ := s54_lb_ok nds hi
  have mle := (s54_mod_ok nds hi).2.1
  have i2 : 2 ≤ i ∧ i < 824 := hi
  have hs : Tab.sa i = 0x110000 + 32 * i := rfl
  have w0 := rowW54 hE (i := i) (k := 0) (by omega) i2.2 (by omega)
  have w1 := rowW54 hE (i := i) (k := 1) (by omega) i2.2 (by omega)
  have v0 := row_ok (nds := nds) (i := i) (k := 0) (by omega) i2.2 (by omega)
  have v1 := row_ok (nds := nds) (i := i) (k := 1) (by omega) i2.2 (by omega)
  rw [Nat.mul_zero, Nat.add_zero, ← r9] at v0 w0
  rw [Nat.mul_one, ← ad8, ← r9] at v1 w1
  generalize hn : es.length = n at *
  obtain ⟨u, run, pc, -, x25, mv0, mv1, mw, m0, g, hO⟩ := s54_ms_append_safe s hpc ((s54T nds).eb i) (Tab.sa i) n hE.s2
    (by rw [w0, w1, r8, ← w_ne6 nds (d := i.log2) (j := 1) (by omega), ← w_ne6 nds (d := i.log2) (j := 0) (by omega)]; exact eb1) r24 r25 e8 (by omega) (by omega) (by omega) (by omega) v0 v1
  have q1 : Eqr s u ((s54T nds).eb i) ((s54T nds).eb i + 24 * n) := Eqr.of_out hO (by omega) (by simp; omega)
  have q2 : Eqr s u ((s54T nds).lb i) ((s54T nds).lb i + 8 * (s54T nds).bt i) :=
    Eqr.of_out hO (by change _ + 8 * s54Mod i ≤ _; omega) (by
      have : (s54T nds).bt i = s54Mod i := rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, this]; omega)
  have lwn : Sr.lw u ((s54T nds).eb i) n = 0 := by unfold Sr.lw; rw [mw, r12]; rfl
  have gl : ∀ j < n, (es ++ [e]).getD j default = es.getD j default := fun j hj => List.getD_append _ _ _ _ (by omega)
  have gn : (es ++ [e]).getD n default = e := by rw [List.getD_append_right _ _ _ _ (by omega), hn, Nat.sub_self]; rfl
  have ll : (es ++ [e]).length = n + 1 := by rw [List.length_append, hn]; rfl
  refine ⟨u, run, pc, ⟨⟨(g _ (by decide)).trans r8, (g _ (by decide)).trans r9⟩, (g _ (by decide)).trans r24, x25⟩, ?_, g, hO⟩
  refine ⟨by rw [m0, ll], by rw [ll]; omega, by have := hN.le; rw [ll]; omega, fun j hj => ?_, fun j hj hr => ?_, fun j hj => ?_, ?_⟩
  · by_cases c : j < n
    · rw [gl j c]; exact EntAt.congr q1 (by omega) (hN.ents j (by omega))
    · obtain rfl : j = n := by rw [ll] at hj; omega
      rw [gn]
      exact ⟨⟨mv0.trans r10, mv1.trans r11, hv⟩, by rw [lwn, l0, l1]; rfl, by omega, by omega⟩
  · by_cases c : j < n
    · rw [fld_congr q1 c]; exact hN.nx j (by omega) hr
    · obtain rfl : j = n := by rw [ll] at hj; omega
      unfold fld; rw [lwn]; rfl
  · by_cases c : j < n
    · rw [fld_congr q1 c]
      rcases hN.us j (by omega) with k | ⟨k, k'⟩
      · exact Or.inl k
      · exact Or.inr ⟨k, twin_app54 (by omega) k'⟩
    · obtain rfl : j = n := by rw [ll] at hj; omega
      left; unfold fld; rw [lwn]; rfl
  · intro x hx
    rw [inRes_app54 (by have := hN.le; rw [hn]; omega)]
    exact (hN.bk.congr q1 q2 fun k hk => lt_of_lt_of_le (List.mem_range.mp hk) (by have := hN.le; rw [← hn] at *; omega)) x hx

/-! ### The nonce loop (ms 88–91) -/

theorem SEnv.stgB {nds : List (List Node)} {s t : MachineState} (h : SEnv nds s)
    (hr : ∀ r ∈ envRegs, t.getReg r = s.getReg r)
    (hm : ∀ a, a < MEMORY_BYTES → (0x1000 ≤ a ∧ a < 0x1040 ∨ 0xfffd30 ≤ a) →
      t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) (hs : TipStaged128 t nds) : SEnv nds t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  refine ⟨(hr _ (by decide)).trans h.sp, (hr _ (by decide)).trans h.gp, (hr _ (by decide)).trans h.s2,
   (hr _ (by decide)).trans h.s3, (hr _ (by decide)).trans h.s4, (hr _ (by decide)).trans h.s5,
   (hr _ (by decide)).trans h.s6, (hr _ (by decide)).trans h.s7, fun i hi => ?_, hs,
   (hm 0x1008 (by omega) (Or.inl ⟨by omega, by omega⟩)).trans h.z8,
   (hm 0x1030 (by omega) (Or.inl ⟨by omega, by omega⟩)).trans h.z48,
   (hm 0x1038 (by omega) (Or.inl ⟨by omega, by omega⟩)).trans h.z56⟩
  have := h.tab i hi
  rw [show (0xfffd30#64 : Word) = BitVec.ofNat 64 0xfffd30 from rfl, ad8] at this ⊢
  rw [hm _ (by omega) (Or.inr (by omega))]; exact this

theorem tipE54 {c : Ctx} (plain : Signer.Plain c) {nds : List (List Node)} {i k x m : Nat} {es : List PEnt}
    (hF : Fits (s54T nds) c (.tip 5) i k x) (h : es.length < 5) :
    tipsP c k x (m + 1) es = hQuery (Scheme.Fold.wireFoldLeaf 3 0 (TopE.physical 3 i) es.length
      (nds.getD (TopE.physical 3 i) [])) >>= fun a => tipsP c k x m (es ++ [⟨merkleNodeOf a, 0, 0, 0⟩]) := by
  have p : ∀ k i a, c.finish k i a = pure (merkleNodeOf a, 0) := plain
  rw [tipsP.eq_2]
  simp only [tipP, bind_assoc, pure_bind, p, tip_q54 hF h]

/-- What one nonce leaves at its node. -/
structure NI54 (nds : List (List Node)) (i rd : Nat) (s u : MachineState) (es : List PEnt) : Prop where
  env : SEnv nds u
  at_ : AtS (s54T nds) u i es.length
  node : S54NodeL (s54T nds) u i rd es
  mark : MarkZ u
  regs : RegsPreserved allClob s u
  mem : MemEqOutside (S54Wr (s54T nds)) s u
  chg : S54ChgN (s54T nds) (· = i) s u

theorem NI54.trans {nds : List (List Node)} {i rd : Nat} {s t u : MachineState} {es es' : List PEnt}
    (h : NI54 nds i rd s t es) (h' : NI54 nds i rd t u es') : NI54 nds i rd s u es' :=
  ⟨h'.env, h'.at_, h'.node, h'.mark, h.regs.trans h'.regs (fun _ h => h) (fun _ h => h),
    fun a ha => (h'.mem a ha).trans (h.mem a ha), S54ChgN.trans' h.chg h'.chg (fun _ h => h) (fun _ h => h)⟩

/-- After the nonce loop. -/
def nP54 (nds : List (List Node)) (i rd : Nat) (s : MachineState) (m : Nat) : MachineState → List PEnt → Nat → Nat → Prop :=
  fun u es' _ n => n = m ∧ es'.length = 5 ∧ u.pc = ad MB 92 ∧ NI54 nds i rd s u es'

set_option maxHeartbeats 3200000 in
/-- One nonce: ms 88 → 88. -/
theorem nonce54 {c : Ctx} (plain : Signer.Plain c) {nds : List (List Node)} {i k x rd m : Nat}
    (hF : Fits (s54T nds) c (.tip 5) i k x) (hi : (s54T nds).Nd i) (es : List PEnt) (s : MachineState)
    (hl : es.length < 5) (hpc : s.pc = ad MB 88) (hE : SEnv nds s) (hA : AtS (s54T nds) s i es.length)
    (hN : S54NodeL (s54T nds) s i rd es) (hmk : MarkZ s)
    (IH : ∀ (u : MachineState) (e : PEnt), u.pc = ad MB 88 → NI54 nds i rd s u (es ++ [e]) →
      AmtS u (tipsP c k x m (es ++ [e])) (42 * m + 1) (nP54 nds i rd u m)) :
    AmtS s (tipsP c k x (m + 1) es) (42 * (m + 1) + 1) (nP54 nds i rd s (m + 1)) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hV : VM_LO = 0xf80000 := rfl
  have hEH : S54_ENT_HI = 0x58c000 := rfl
  have hTH : S54_TAB_HI = 0xddf000 := rfl
  have hSP : S54_SP_F = 0xfffca0 := rfl
  have hMK : aMK = 0x124000 := rfl
  obtain ⟨f1, f2, -, -, -⟩ := id hF
  change 412 ≤ i at f1
  change i < 2 * 412 at f2
  have i2 : 2 ≤ i ∧ i < 824 := hi
  obtain ⟨eF, e8, e0, eB⟩ := s54_eb_ok nds hi
  have hs : Tab.sa i = 0x110000 + 32 * i := rfl
  have hroom : (s54T nds).room i = 5 := by simp [Tab.room, s54T, show ¬ i < 412 by omega]
  set n := es.length with hn_def
  set lf := TopE.physical 3 i with hlf
  have lf_lt : lf < 412 := by
    rw [hlf]; unfold TopE.physical; change (if i < 512 then 312 + (i - 412) else i - 512) < 412; split <;> omega
  obtain ⟨s1, t1, p1, g1, m1⟩ := lN s hpc
  rw [hA.2.2, hE.s5, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), if_neg (by omega)] at p1
  obtain ⟨s2, t2, p2, ra2, g2, m2⟩ := bcall (k := 89) (w := 0x4fc000ef#32) (off := 1276#21) (tgt := S54_PC_ms_htip)
    (by decide) (by decide) rfl (by decide) s1 p1
  have k2 : ∀ r, r ≠ .x1 → s2.getReg r = s.getReg r := fun r hr => (g2 r (by simp [hr])).trans (g1 r)
  have M2 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have H := s54_ms_htip_safe s2 p2 nds i n f1 (by omega) (by omega) ((k2 _ (by decide)).trans hE.gp)
    ((k2 _ (by decide)).trans hA.1.1) ((k2 _ (by decide)).trans hA.2.2) (hE.stg.frame fun a _ _ _ => M2 _)
  dsimp only at H
  rw [tipE54 plain hF hl]
  have H' := AmtS.of_run (k1 := 26) (n := 1) (Q := fun t a _ bl => bl = 1 ∧ t.pc = ad MB 90 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧ t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧ t.getReg .x12 = 0#64 ∧
      TipStaged128 t nds ∧ RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s2 t ∧
      MemEqOutside [(0x70000 + 128 * lf, 0x70000 + 128 * lf + 8), (0x1040, 0x1060)] s2 t) H le_rfl
    (fun t a c ⟨h1, h2, h3, h4, h5, h6, h7, _, _, h10, _⟩ _ => ⟨h10, rfl, by rw [h1, ra2], h2, h3, h4, h5, h6, h7⟩)
  refine (AmtS.steps (k1 := 2) (K := 42 * m + 41) (t1.trans t2) (by omega) (AmtS.bind H' (by omega) ?_)).mono (by omega)
    fun _ _ _ _ _ h => h
  rintro s3 a k3 n3 hk3 ⟨hb3, q3, v10, v11, v12, stg3, g3, o3⟩
  obtain ⟨s4, t4, p4, ra4, g4, m4⟩ := bcall (k := 90) (w := 0x58c000ef#32) (off := 1420#21) (tgt := S54_PC_ms_append)
    (by decide) (by decide) rfl (by decide) s3 q3
  have k4 : ∀ r, r ∉ [.x1, .x5, .x6, .x7, .x10, .x11, .x12] → s4.getReg r = s.getReg r := fun r hr => by
    rw [g4 r (fun h => hr (by simp_all)), g3 r (fun h => hr (by simp_all)), k2 r (fun h => hr (by simp_all))]
  have O4 : ∀ a : Word, (a.toNat < 0x70000 + 128 * lf ∨ 0x70000 + 128 * lf + 8 ≤ a.toNat) →
      (a.toNat < 0x1040 ∨ 0x1060 ≤ a.toNat) → s4.getMem a = s.getMem a := fun a h1 h2 => by
    rw [m4, o3 a (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨h1, h2⟩), M2]
  have E4 : SEnv nds s4 := SEnv.stgB hE (fun r hr => k4 r (by revert r; decide))
    (fun a ha h => O4 _ (by rw [tn ha.le]; omega) (by rw [tn ha.le]; omega))
    (stg3.frame fun a _ _ _ => m4 _)
  have A4 : AtS (s54T nds) s4 i n :=
    ⟨⟨(k4 _ (by decide)).trans hA.1.1, (k4 _ (by decide)).trans hA.1.2⟩, (k4 _ (by decide)).trans hA.2.1,
      (k4 _ (by decide)).trans hA.2.2⟩
  have N4 : S54NodeL (s54T nds) s4 i rd es := S54NodeL.frameZ hi (fun a ha => by
    have := s54Own_range nds i2.2 ha
    exact O4 _ (by rw [tn (by omega)]; omega) (by rw [tn (by omega)]; omega)) hN
  obtain ⟨s5, t5, p5, A5, N5, g5, o5⟩ := app54 (e := ⟨merkleNodeOf a, 0, 0, 0⟩) p4 E4 hi A4 N4 (by omega)
    ((g4 _ (by decide)).trans v10) ((g4 _ (by decide)).trans v11) (merkle_hiBit_zero (inMerkle_merkleNodeOf a))
    ((g4 _ (by decide)).trans v12) rfl rfl
  rw [ra4] at p5
  obtain ⟨s6, t6, p6, g6, m6⟩ := jN s5 p5
  have far : ∀ a : Word, (a.toNat < 0x70000 + 128 * lf ∨ 0x70000 + 128 * lf + 8 ≤ a.toNat) →
      (a.toNat < 0x1040 ∨ 0x1060 ≤ a.toNat) →
      (a.toNat < (s54T nds).eb i + 24 * n ∨ (s54T nds).eb i + 24 * (n + 1) ≤ a.toNat) →
      (a.toNat < Tab.sa i ∨ Tab.sa i + 8 ≤ a.toNat) → s6.getMem a = s.getMem a := fun a h1 h2 h3 h4 => by
    rw [m6, o5 a (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨h3, h4⟩),
      O4 a h1 h2]
  have key : ∀ r ∈ [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x25], r ∈ allClob := by decide
  have G6 : RegsPreserved allClob s s6 := fun r hr => by
    have kA : ∀ r ∈ [Reg.x5, .x6, .x13, .x25], r ∈ allClob := by decide
    have kB : ∀ r ∈ [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x12], r ∈ allClob := by decide
    rw [g6 r, g5 r (fun h => hr (kA r h)), k4 r (fun h => hr (kB r h))]
  have ll : (es ++ [(⟨merkleNodeOf a, 0, 0, 0⟩ : PEnt)]).length = n + 1 := by simp [hn_def]
  have E6 : SEnv nds s6 := SEnv.frameB E4 (fun r hr => by
      rw [g6 r, g5 r (by revert r; decide)])
    (fun y hy h => by
      rw [m6, o5 _ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; rw [tn hy.le]; omega)])
  have NI : NI54 nds i rd s s6 (es ++ [⟨merkleNodeOf a, 0, 0, 0⟩]) := by
    refine ⟨E6, ?_, S54NodeL.frameZ hi (fun _ _ => m6 _) N5, fun j hj => ?_, G6, fun y hy => ?_, ?_⟩
    · rw [ll]
      exact ⟨⟨(g6 _).trans A5.1.1, (g6 _).trans A5.1.2⟩, (g6 _).trans A5.2.1, (g6 _).trans A5.2.2⟩
    · have := hmk j hj
      rw [far _ (by rw [tn (by omega)]; omega) (by rw [tn (by omega)]; omega) (by rw [tn (by omega)]; omega)
        (by rw [tn (by omega)]; omega)]; exact this
    · have a1 := hy _ List.mem_cons_self
      have a2 := hy (0x70000, 0x84c00) (by simp)
      have a3 := hy (0x110000, S54_TAB_HI) (by simp)
      dsimp only at a1 a2 a3
      exact far y (by omega) (by omega) (by omega) (by omega)
    · intro y a1 a2 a3 a4 a5
      have o := a5 i (by omega) (by change i < 2 * 412; omega) rfl
      simp only [Scr] at a2
      refine far _ ?_ ?_ ?_ ?_ <;> rw [tn a1.le]
      · omega
      · omega
      · by_contra hc
        exact o (Or.inr ⟨hi, Or.inl ⟨by omega, by rw [hroom]; omega⟩⟩)
      · by_contra hc
        exact o (Or.inl ⟨by omega, by omega⟩)
  refine (AmtS.steps (k1 := 14) (K := 42 * m + 1)
    (Q := fun u b _ m' => nP54 nds i rd s (m + 1) u b 0 (n3 + m'))
    ((t4.trans t5).trans t6) (by omega)
    ((IH s6 _ p6 NI).mono le_rfl fun u b _ n' _ ⟨c1, c2, c3, c4⟩ => ⟨by omega, c2, c3, NI.trans c4⟩)).mono (by omega)
    fun _ _ _ _ _ h => h

theorem nloop54 {c : Ctx} (plain : Signer.Plain c) {nds : List (List Node)} {i k x rd : Nat}
    (hF : Fits (s54T nds) c (.tip 5) i k x) (hi : (s54T nds).Nd i) :
    ∀ (m : Nat) (s : MachineState) (es : List PEnt), es.length + m = 5 → s.pc = ad MB 88 → SEnv nds s →
      AtS (s54T nds) s i es.length → S54NodeL (s54T nds) s i rd es → MarkZ s →
      AmtS s (tipsP c k x m es) (42 * m + 1) (nP54 nds i rd s m)
  | 0, s, es, hm, hpc, hE, hA, hN, hmk => by
    obtain ⟨s1, t1, p1, g1, m1⟩ := lN s hpc
    rw [hA.2.2, hE.s5, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), if_pos (by omega)] at p1
    rw [tipsP.eq_1]
    refine AmtS.steps (k1 := 1) (K := 0) t1 le_rfl (AmtS.pure ⟨rfl, by omega, p1, ?_⟩)
    exact ⟨hE.keep (fun r _ => g1 r) m1, ⟨⟨(g1 _).trans hA.1.1, (g1 _).trans hA.1.2⟩, (g1 _).trans hA.2.1, (g1 _).trans hA.2.2⟩,
      S54NodeL.frameZ hi (fun _ _ => m1 _) hN, fun j hj => (m1 _).trans (hmk j hj), fun r _ => g1 r, fun a _ => m1 a,
      fun a _ _ _ _ _ => m1 _⟩
  | m + 1, s, es, hm, hpc, hE, hA, hN, hmk =>
    nonce54 plain hF hi es s (by omega) hpc hE hA hN hmk fun u e pu ni =>
      nloop54 plain hF hi m u (es ++ [e]) (by simp; omega) pu ni.env ni.at_ ni.node ni.mark

set_option maxHeartbeats 3200000 in
/-- **`S54TipStmt`.** -/
theorem tip_spec54 : S54TipStmt := by
  intro nds c i k x es s plain hE hi hF hpc hA hmk hN hle
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hV : VM_LO = 0xf80000 := rfl
  have hTH : S54_TAB_HI = 0xddf000 := rfl
  have hES : aES = 0x130000 := rfl
  have hMK : aMK = 0x124000 := rfl
  have i2 : 2 ≤ i ∧ i < 824 := hi
  have hs : Tab.sa i = 0x110000 + 32 * i := rfl
  have esa : s.getReg .x22 + s.getReg .x8 <<< 5 = BitVec.ofNat 64 (Tab.sa i) := by
    rw [hE.s6, hA.1, show (0x110000#64 : Word) = BitVec.ofNat 64 0x110000 from rfl,
      show BitVec.ofNat 64 i <<< 5 = BitVec.ofNat 64 (32 * i) by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq]; omega,
      ad8]; rfl
  obtain ⟨s1, t1, p1, x24, x25, g1, m1⟩ := pN s hpc (by rw [esa]; exact ok_lo (by omega) (by omega))
  rw [esa] at x24 x25
  rw [hN.cnt] at x25
  have E1 : SEnv nds s1 := hE.keepC g1 (hm := m1)
  have A1 : AtS (s54T nds) s1 i es.length := ⟨⟨(g1 _ (by decide)).trans hA.1, (g1 _ (by decide)).trans hA.2⟩, x24, x25⟩
  have H := nloop54 (rd := es.length) plain hF hi (5 - es.length) s1 es (by omega) p1 E1 A1
    (S54NodeL.frameZ hi (fun _ _ => m1 _) hN) (fun j hj => (m1 _).trans (hmk j hj))
  rw [← bind_pure (tipsP c k x (5 - es.length) es)]
  refine (AmtS.steps (k1 := 3) (K := 42 * (5 - es.length) + 1 + (25 + tail54 5 5 (zw54 i))) t1 le_rfl
    (AmtS.bind H (by omega) ?_)).mono (by simp only [wTip54, cE54]; omega) fun _ _ _ _ _ h => h
  rintro s2 es' k2 n2 hk2 ⟨hn2, hlen, q2, NI⟩
  have A2 := NI.at_
  rw [hlen] at A2
  obtain ⟨s3, t3, p3, x5, x26, g3, m3⟩ := sN s2 q2 (by rw [A2.2.1, ad8]; exact ok_lo (by omega) (by omega))
  rw [A2.2.1, ad8] at m3
  obtain ⟨s4, t4, p4, z26, g4, w4, o4⟩ := fillN 5 0 5 s3 rfl (by omega) (by omega) p3 x5 x26
    ((g3 _ (by decide)).trans A2.2.2)
  obtain ⟨s5, t5, p5, g5, m5⟩ := xN s4 p4
  have G5 : RegsPreserved [.x5, .x26] s2 s5 := fun r hr => by rw [g5, g4 r hr, g3 r hr]
  have far5 : ∀ a : Word, (a.toNat < aES ∨ aES + 40 ≤ a.toNat) → a ≠ BitVec.ofNat 64 (Tab.sa i + 8) →
      s5.getMem a = s2.getMem a := fun a h1 h2 => by
    rw [m5, o4 a (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega), m3, if_neg h2]
  have farN : ∀ y, y < MEMORY_BYTES → (y < aES ∨ aES + 40 ≤ y) → y ≠ Tab.sa i + 8 →
      s5.getMem (BitVec.ofNat 64 y) = s2.getMem (BitVec.ofNat 64 y) := fun y hy h1 h2 =>
    far5 _ (by rw [tn hy.le]; exact h1) (ne' hy.le (by omega) h2)
  have E5 : SEnv nds s5 := SEnv.frameB NI.env (fun r hr => G5 r (by revert r; decide))
    (fun y hy h => farN y hy (by omega) (by omega))
  have N5 : S54NodeL (s54T nds) s5 i es.length es' := S54NodeL.frameW hi (fun y hy hn => by
    have := s54Own_range nds i2.2 hy
    rcases hy with hy | ⟨-, hy | hy | hy⟩
    · exact farN y (by omega) (by omega) (by omega)
    · have := s54_eb_ok nds hi; simp only [S54_ENT_HI] at this
      exact farN y (by omega) (by omega) (by omega)
    · have := s54_lb_ok nds hi; simp only [S54_TAB_LO] at this
      exact farN y (by omega) (by omega) (by omega)
    · have := s54_ub_ok nds hi; simp only [S54_TAB_LO] at this
      exact farN y (by omega) (by omega) (by omega)) NI.node
  have hnF : s5.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 5 := by
    rw [m5, o4 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; rw [tn (by omega)]; omega),
      m3, if_pos rfl, A2.2.2]
  obtain ⟨u, nu, cu, hnu, ru, P⟩ := tail_spec54 (out := List.range 5) E5 hi p5 ⟨(G5 _ (by decide)).trans A2.1.1, (G5 _ (by decide)).trans A2.1.2⟩
    (fun j hj => (farN _ (by omega) (by omega) (by omega)).trans (NI.mark j hj))
    (by rw [G5 _ (by decide), A2.2.2, hlen]) (by rw [g5, z26, List.length_range])
    N5 hnF (by omega) (by omega)
    (fun j hj => by rw [m5, w4 j (by omega) (by simpa using hj), List.getElem_range]) (by simp)
    (fun j hj => by rw [hlen]; exact List.mem_range.mp hj) List.nodup_range
  rw [List.length_range, hlen] at hnu
  refine (AmtS.steps (k1 := 25 + tail54 5 5 (zw54 i)) (K := 0) (((t3.trans t4).trans t5).trans ru) (by omega)
    (AmtS.pure ?_)).mono (by omega) fun _ _ _ _ _ h => h
  refine ⟨by omega, hlen, ?_⟩
  rw [hlen]
  have kC : ∀ r ∈ [Reg.x5, .x26], r ∈ allClob := by decide
  have kD : ∀ r ∈ [Reg.x5, .x24, .x25], r ∈ allClob := by decide
  exact ⟨P.env, g1.trans (NI.regs.trans (G5.trans P.regs (fun r h => kC r h) (fun _ h => h)) (fun _ h => h) (fun _ h => h))
      (fun r h => kD r h) (fun _ h => h),
    fun a ha => by
      have a1 := ha (0x110000, S54_TAB_HI) (by simp)
      dsimp only at a1
      rw [P.mem a ha, far5 a (by omega) (by rintro rfl; rw [tn (by omega)] at a1; omega), NI.mem a ha, m1],
    fun a a1 a2 a3 a4 a5 => by
      rw [P.chg a a1 a2 a3 a4 a5, farN a a1 (by omega) (by
        rintro rfl; exact a5 i (by omega) (by change i < 2 * 412; omega) rfl (Or.inl ⟨by omega, by omega⟩)),
        NI.chg a a1 a2 a3 a4 a5, m1],
    P.pc, P.at_, P.mark, P.node⟩

/-- The batch phase, given the join step. -/
theorem s54_batch_top_of_join (hJ : S54JoinStmt) : S54BatchTop' s54W_B s54cB := s54_batch_top_of tip_spec54 hJ

end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch

/-! ## Lazy phase -/

/-! # Lazy phase of `ms_search` (ms 11–36): `S54LazyTop' 200 200`. Generated from srch/L/ol/LzL1..LzL11. -/


set_option Elab.async false

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolfCandidate.S2769.Top

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Lazy phase (`m1`, ms 11–35): framework and control blocks -/

/-- The nonce words of the tip staging, which `ms_htip` overwrites. -/
def LzNz (a : Nat) : Prop := 0x70000 ≤ a ∧ a < 0x7ce00 ∧ a % 128 < 8

/-- Same memory except scratch, nonce words and the addresses in `A`. -/
def LzSame (nds : List (List Node)) (A : Nat → Prop) (s t : MachineState) : Prop :=
  ∀ a < MEMORY_BYTES, ¬ Scr (s54T nds) a → ¬ LzNz a → ¬ A a → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)

def LzKeep (nds : List (List Node)) (s t : MachineState) : Prop :=
  RegsPreserved allClob s t ∧ MemEqOutside (S54Wr (s54T nds)) s t

structure LzInv (nds : List (List Node)) (i : Nat) (s u : MachineState) : Prop where
  env : SEnv nds u
  keep : LzKeep nds s u
  same : LzSame nds (S54SubO (s54T nds) i) s u

theorem LzSame.trans {nds : List (List Node)} {A : Nat → Prop} {s t u : MachineState} (h : LzSame nds A s t) (h' : LzSame nds A t u) :
    LzSame nds A s u := fun a ha h1 h2 h3 => (h' a ha h1 h2 h3).trans (h a ha h1 h2 h3)
theorem LzSame.mono {nds : List (List Node)} {A B : Nat → Prop} {s t : MachineState} (h : LzSame nds A s t) (hA : ∀ a, A a → B a) :
    LzSame nds B s t := fun a ha h1 h2 h3 => h a ha h1 h2 fun h4 => h3 (hA a h4)
theorem LzSame.of_eq {nds : List (List Node)} {A : Nat → Prop} {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) :
    LzSame nds A s t := fun _ _ _ _ _ => h _
theorem lz_own_nz {nds : List (List Node)} {j a : Nat} (hj : j < 824) (ho : S54Own (s54T nds) j a) : ¬ LzNz a := by
  have := s54Own_range nds hj ho; unfold LzNz; omega
theorem LzSame.own {nds : List (List Node)} {A : Nat → Prop} {s t : MachineState} (h : LzSame nds A s t) {j : Nat} (hj : j < 824) {a : Nat}
    (ho : S54Own (s54T nds) j a) (hA : ¬ A a) : t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) :=
  h a (s54Own_scr nds hj ho).2 (s54Own_scr nds hj ho).1 (lz_own_nz hj ho) hA

theorem LzKeep.trans {nds : List (List Node)} {s t u : MachineState} (h : LzKeep nds s t) (h' : LzKeep nds t u) : LzKeep nds s u :=
  ⟨h.1.trans h'.1 (fun _ h => h) (fun _ h => h), fun a ha => (h'.2 a ha).trans (h.2 a ha)⟩
theorem LzKeep.of_eq {nds : List (List Node)} {s t : MachineState} (h : RegsPreserved allClob s t) (h' : ∀ a, t.getMem a = s.getMem a) :
    LzKeep nds s t := ⟨h, fun a _ => h' a⟩
theorem LzKeep.refl (nds : List (List Node)) (s : MachineState) : LzKeep nds s s := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem LzInv.trans {nds : List (List Node)} {i : Nat} {s t u : MachineState} (h : LzInv nds i s t) (h' : LzInv nds i t u) : LzInv nds i s u :=
  ⟨h'.env, h.keep.trans h'.keep, h.same.trans h'.same⟩

/-- A node outside the subtree of `i` has no address there. -/
theorem lz_subO_not {nds : List (List Node)} {i j a : Nat} (hi : 1 ≤ i) (hj : 1 ≤ j) (hj' : j < 824)
    (ho : S54Own (s54T nds) j a) (h : ¬ Sub i j) : ¬ S54SubO (s54T nds) i a :=
  S54SubO.not hi hj hj' ho h

/-- Rows: a word of the table, as `Tab.w`. -/
theorem lz_rowT {nds : List (List Node)} {s : MachineState} (h : SEnv nds s) {i k : Nat} (h1 : 1 ≤ i) (hi : i < 824) (hk : k < 8) (hk6 : k ≠ 6) :
    s.getMem (BitVec.ofNat 64 ((s54T nds).row i + 8 * k)) = (s54T nds).w i.log2 k := by
  rw [rowW54 h h1 hi hk, w_ne6 nds hk6]

/-! ### Blocks -/

shrincs_block lzC := symRun {} ((CODE_ms_search.drop 16).take 1) 0x1000#64 1
shrincs_block lzL := symRun {} ((CODE_ms_search.drop 17).take 2) 0x1000#64 2
shrincs_block lzD := symRun {} ((CODE_ms_search.drop 19).take 6) 0x1000#64 6
shrincs_block lzP := symRun {} ((CODE_ms_search.drop 26).take 2) 0x1000#64 2
shrincs_block lzJ := symRun {} ((CODE_ms_search.drop 29).take 1) 0x1000#64 1
shrincs_block lzT := symRun {} ((CODE_ms_search.drop 30).take 1) 0x1000#64 1
shrincs_block lzA := symRun {} ((CODE_ms_search.drop 33).take 1) 0x1000#64 1
shrincs_block lzK := symRun {} ((CODE_ms_search.drop 35).take 1) 0x1000#64 1

/-- Steps that keep all memory and the registers out of `cl`. -/
structure LzBlk (n p : Nat) (cl : List Reg) (s t : MachineState) : Prop where
  run : SafeSteps s54KgImage s n n t
  pc : t.pc = ad MB p
  regs : RegsPreserved cl s t
  mem : ∀ a, t.getMem a = s.getMem a

theorem lz_branchC (s : MachineState) (hpc : s.pc = ad MB 16) :
    ∃ t, LzBlk 1 (if ¬ (s.getReg .x25).toNat < (s.getReg .x5).toNat then 79 else 17) [] s t := by
  refine ⟨_, ⟨symRun_safe_reloc lzC rfl (CodeAt.sub codeAt_ms_search 16 1 (by decide)) s hpc (by trivial), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩⟩
  rw [SymState.toState_pc]; dsimp only [lzC.res, E.eval, BinOp.eval, CmpOp.eval]; exact pcT (cV _ _) rfl rfl

theorem lz_look (s : MachineState) (hpc : s.pc = ad MB 17) (hv : safeAccessValid (s.getReg .x24 + 24#64) 8 = true) :
    ∃ t, LzBlk 2 (if s.getMem (s.getReg .x24 + 24#64) = 0#64 then 19 else 25) [.x7] s t := by
  refine ⟨_, ⟨symRun_safe_reloc lzL rfl (CodeAt.sub codeAt_ms_search 17 2 (by decide)) s hpc (by
    simp only [Result.obligsSafe, lzL.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval]; exact hv), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩⟩
  rw [SymState.toState_pc]; dsimp only [lzL.res, E.eval, BinOp.eval, CmpOp.eval]; exact pcF (cN _ _) rfl rfl

theorem lz_down (s : MachineState) (hpc : s.pc = ad MB 19) (hv : safeAccessValid (s.getReg .x24 + 8#64) 8 = true) :
    ∃ t, LzBlk 6 11 [.x5, .x8, .x9] s t ∧ t.getReg .x8 = s.getReg .x8 <<< 1 + (s.getMem (s.getReg .x24 + 8#64) &&& 1#64) ∧
      t.getReg .x9 = s.getReg .x9 + 64#64 := by
  refine ⟨_, ⟨symRun_safe_reloc lzD rfl (CodeAt.sub codeAt_ms_search 19 6 (by decide)) s hpc (by
    simp only [Result.obligsSafe, lzD.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval]; exact hv), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩, ?_, ?_⟩
  · rw [SymState.toState_pc]; exact bv_reloc_off MB _ 0xfe0#64 _ rfl
  · simp only [SymState.toState_getReg, lzD.res, RegFile.get, E.eval, BinOp.eval]; rfl
  · simp only [SymState.toState_getReg, lzD.res, RegFile.get, E.eval, BinOp.eval]

theorem lz_branchP (s : MachineState) (hpc : s.pc = ad MB 26) :
    ∃ t, LzBlk 2 (if s.getReg .x8 = 1#64 then 36 else 28) [.x6] s t := by
  refine ⟨_, ⟨symRun_safe_reloc lzP rfl (CodeAt.sub codeAt_ms_search 26 2 (by decide)) s hpc (by trivial), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩⟩
  rw [SymState.toState_pc]; dsimp only [lzP.res, E.eval, BinOp.eval, CmpOp.eval]; exact pcT (cE _ _) rfl rfl

theorem lz_jumpJ (s : MachineState) (hpc : s.pc = ad MB 29) : ∃ t, LzBlk 1 32 [] s t := by
  refine ⟨_, ⟨symRun_safe_reloc lzJ rfl (CodeAt.sub codeAt_ms_search 29 1 (by decide)) s hpc (by trivial), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩⟩
  rw [SymState.toState_pc]; dsimp only [lzJ.res, E.eval]; exact bv_reloc_off MB _ _ _ rfl


theorem lz_branchT (s : MachineState) (hpc : s.pc = ad MB 30) :
    ∃ t, LzBlk 1 (if ¬ (s.getReg .x25).toNat < (s.getReg .x21).toNat then 79 else 31) [] s t := by
  refine ⟨_, ⟨symRun_safe_reloc lzT rfl (CodeAt.sub codeAt_ms_search 30 1 (by decide)) s hpc (by trivial), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩⟩
  rw [SymState.toState_pc]; dsimp only [lzT.res, E.eval, BinOp.eval, CmpOp.eval]; exact pcT (cV _ _) rfl rfl

theorem lz_dec (s : MachineState) (hpc : s.pc = ad MB 33) :
    ∃ t, LzBlk 1 34 [.x10] s t ∧ t.getReg .x10 = s.getReg .x25 + 18446744073709551615#64 := by
  refine ⟨_, ⟨symRun_safe_reloc lzA rfl (CodeAt.sub codeAt_ms_search 33 1 (by decide)) s hpc (by trivial), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [lzA.res, E.eval]; exact bv_reloc_off MB _ _ _ rfl
  · simp only [SymState.toState_getReg, lzA.res, RegFile.get, E.eval, BinOp.eval]

theorem lz_jumpK (s : MachineState) (hpc : s.pc = ad MB 35) : ∃ t, LzBlk 1 17 [] s t := by
  refine ⟨_, ⟨symRun_safe_reloc lzK rfl (CodeAt.sub codeAt_ms_search 35 1 (by decide)) s hpc (by trivial), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩⟩
  rw [SymState.toState_pc]; dsimp only [lzK.res, E.eval]; exact bv_reloc_off MB _ _ _ rfl

end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch



set_option Elab.async false

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolfCandidate.S2769.Top

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Lazy phase: `ms_append` for any entry -/

theorem lz_app {nds : List (List Node)} {s : MachineState} {i rd : Nat} {es : List PEnt} {e : PEnt}
    (hpc : s.pc = S54_PC_ms_append) (hE : SEnv nds s) (hi : (s54T nds).Nd i) (hA : AtS (s54T nds) s i es.length)
    (hN : S54NodeL (s54T nds) s i rd es) (hlt : es.length < (s54T nds).room i)
    (r10 : s.getReg .x10 = nodeLo0 e.v) (r11 : s.getReg .x11 = nodeLo1 e.v) (hv : nodeHiBit e.v = 0)
    (r12 : s.getReg .x12 = BitVec.ofNat 64 (e.li + 2 ^ 16 * e.ri)) (l0 : e.li < 2 ^ 16) (l1 : e.ri < 2 ^ 16) :
    ∃ t, SafeSteps s54KgImage s 12 18 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ AtS (s54T nds) t i (es.length + 1) ∧
      S54NodeL (s54T nds) t i rd (es ++ [e]) ∧ RegsPreserved [.x5, .x6, .x13, .x25] s t ∧
      MemEqOutside [((s54T nds).eb i + 24 * es.length, (s54T nds).eb i + 24 * (es.length + 1)), (Tab.sa i, Tab.sa i + 8)] s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hV : VM_LO = 0xf80000 := rfl
  have hEH : S54_ENT_HI = 0x58c000 := rfl
  have hTL : S54_TAB_LO = 0x5b8000 := rfl
  have hTH : S54_TAB_HI = 0xddf000 := rfl
  obtain ⟨⟨r8, r9⟩, r24, r25⟩ := hA
  obtain ⟨eb1, e8, e0, eB⟩ := s54_eb_ok nds hi
  obtain ⟨-, l8, lL, lH⟩ := s54_lb_ok nds hi
  have mle := (s54_mod_ok nds hi).2.1
  have i2 : 2 ≤ i ∧ i < 824 := hi
  have hs : Tab.sa i = 0x110000 + 32 * i := rfl
  have w0 := rowW54 hE (i := i) (k := 0) (by omega) i2.2 (by omega)
  have w1 := rowW54 hE (i := i) (k := 1) (by omega) i2.2 (by omega)
  have v0 := row_ok (nds := nds) (i := i) (k := 0) (by omega) i2.2 (by omega)
  have v1 := row_ok (nds := nds) (i := i) (k := 1) (by omega) i2.2 (by omega)
  rw [Nat.mul_zero, Nat.add_zero, ← r9] at v0 w0
  rw [Nat.mul_one, ← ad8, ← r9] at v1 w1
  generalize hn : es.length = n at *
  obtain ⟨u, run, pc, -, x25, mv0, mv1, mw, m0, g, hO⟩ := s54_ms_append_safe s hpc ((s54T nds).eb i) (Tab.sa i) n hE.s2
    (by rw [w0, w1, r8, ← w_ne6 nds (d := i.log2) (j := 1) (by omega), ← w_ne6 nds (d := i.log2) (j := 0) (by omega)]; exact eb1) r24 r25 e8 (by omega) (by omega) (by omega) (by omega) v0 v1
  have q1 : Eqr s u ((s54T nds).eb i) ((s54T nds).eb i + 24 * n) := Eqr.of_out hO (by omega) (by simp; omega)
  have q2 : Eqr s u ((s54T nds).lb i) ((s54T nds).lb i + 8 * (s54T nds).bt i) :=
    Eqr.of_out hO (by change _ + 8 * s54Mod i ≤ _; omega) (by
      have : (s54T nds).bt i = s54Mod i := rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, this]; omega)
  have lwn : Sr.lw u ((s54T nds).eb i) n = e.li + 2 ^ 16 * e.ri := by
    unfold Sr.lw; rw [mw, r12, bv_ofNat_toNat_of_lt (by omega)]
  have gl : ∀ j < n, (es ++ [e]).getD j default = es.getD j default := fun j hj => List.getD_append _ _ _ _ (by omega)
  have gn : (es ++ [e]).getD n default = e := by rw [List.getD_append_right _ _ _ _ (by omega), hn, Nat.sub_self]; rfl
  have ll : (es ++ [e]).length = n + 1 := by rw [List.length_append, hn]; rfl
  refine ⟨u, run, pc, ⟨⟨(g _ (by decide)).trans r8, (g _ (by decide)).trans r9⟩, (g _ (by decide)).trans r24, x25⟩, ?_, g, hO⟩
  refine ⟨by rw [m0, ll], by rw [ll]; omega, by have := hN.le; rw [ll]; omega, fun j hj => ?_, fun j hj hr => ?_, fun j hj => ?_, ?_⟩
  · by_cases c : j < n
    · rw [gl j c]; exact EntAt.congr q1 (by omega) (hN.ents j (by omega))
    · obtain rfl : j = n := by rw [ll] at hj; omega
      rw [gn]
      exact ⟨⟨mv0.trans r10, mv1.trans r11, hv⟩, by rw [lwn]; omega, l0, l1⟩
  · by_cases c : j < n
    · rw [fld_congr q1 c]; exact hN.nx j (by omega) hr
    · obtain rfl : j = n := by rw [ll] at hj; omega
      unfold fld; rw [lwn]; omega
  · by_cases c : j < n
    · rw [fld_congr q1 c]
      rcases hN.us j (by omega) with k | ⟨k, k'⟩
      · exact Or.inl k
      · exact Or.inr ⟨k, twin_app54 (by omega) k'⟩
    · obtain rfl : j = n := by rw [ll] at hj; omega
      left; unfold fld; rw [lwn]; omega
  · intro x hx
    rw [inRes_app54 (by have := hN.le; rw [hn]; omega)]
    exact (hN.bk.congr q1 q2 fun k hk => lt_of_lt_of_le (List.mem_range.mp hk) (by have := hN.le; rw [← hn] at *; omega)) x hx

end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch



set_option Elab.async false

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolfCandidate.S2769.Top

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Lazy phase: `ms_read` as a node-level statement -/

theorem lz_sep_rng {nds : List (List Node)} {i j : Nat} (hi : 1 ≤ i ∧ i < 824) (hj : 1 ≤ j ∧ j < 824) (hne : i ≠ j)
    {x y x' y' : Nat} (h1 : ∀ a, x ≤ a → a < y → S54Own (s54T nds) i a) (h2 : ∀ a, x' ≤ a → a < y' → S54Own (s54T nds) j a)
    (hx : x < y) (hx' : x' < y') : y ≤ x' ∨ y' ≤ x := by
  by_contra c
  rcases Nat.le_total x x' with k | k
  · exact hne (s54T_sep nds i j x' hi.1 hi.2 hj.1 hj.2 (h1 x' k (by omega)) (h2 x' le_rfl hx'))
  · exact hne (s54T_sep nds i j x hi.1 hi.2 hj.1 hj.2 (h1 x le_rfl hx) (h2 x k (by omega)))

theorem lz_hd1_rev_zero {l : List Nat} : hd1 l.reverse = 0 ↔ l = [] := by
  cases l using List.reverseRecOn with
  | nil => simp [hd1]
  | append_singleton l z => simp [hd1]

theorem lz_hd1_le {l : List Nat} {n : Nat} (h : ∀ k ∈ l, k < n) : hd1 l ≤ n := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons k l => exact h k List.mem_cons_self

set_option maxHeartbeats 4000000 in
theorem lz_read {nds : List (List Node)} {s : MachineState} (hpc : s.pc = S54_PC_ms_read) (hE : SEnv nds s)
    {p c d st j rd n : Nat} {es es' : List PEnt} (h1 : 1 ≤ p) (h2 : p < 412) (hc : c = 2 * p + st % 2) (hd : d = 2 * p + (st + 1) % 2)
    (hA : AtN (s54T nds) s c) (r10 : s.getReg .x10 = BitVec.ofNat 64 j)
    (hn : s.getMem (BitVec.ofNat 64 (Tab.sa p)) = BitVec.ofNat 64 n) (hst : s.getMem (BitVec.ofNat 64 (Tab.sa p + 8)) = BitVec.ofNat 64 st)
    (hst64 : st + 1 < 2 ^ 64)
    (hN : S54NodeL (s54T nds) s c j es) (hj : j < es.length) (hD : S54NodeL (s54T nds) s d rd es') :
    ∃ t k cyc, k ≤ 75 ∧ SafeSteps s54KgImage s k cyc t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ AtS (s54T nds) t p n ∧
      S54NodeL (s54T nds) t c (j + 1) es ∧ S54NodeL (s54T nds) t d rd es' ∧
      t.getMem (BitVec.ofNat 64 (Tab.sa p + 8)) = BitVec.ofNat 64 (st + 1) ∧
      WaitAt (s54T nds) t p (st + 1) ((inResidue ((s54T nds).bt c) es' (List.range rd) ((es.getD j default).v.toNat % (s54T nds).bt c)).map
        fun k => if (st + 1) % 2 = 1 then (j, k) else (k, j)) ∧
      RegsPreserved [.x5, .x6, .x7, .x8, .x9, .x10, .x13, .x14, .x15, .x24, .x25, .x28, .x29, .x30, .x31] s t ∧
      (∀ a, a < MEMORY_BYTES → ¬ (0xfffca0 + 112 ≤ a ∧ a < 0xfffca0 + 144) → ¬ (S54Own (s54T nds) c a ∧ ¬ (Tab.sa c ≤ a ∧ a < Tab.sa c + 32)) →
        ¬ (Tab.sa p + 8 ≤ a ∧ a < Tab.sa p + 32) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) ∧
      MemEqOutside (S54Wr (s54T nds)) s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hV : VM_LO = 0xf80000 := rfl
  have hVH : VM_HI = 0xfc0000 := rfl
  have hEH : S54_ENT_HI = 0x58c000 := rfl
  have hTL : S54_TAB_LO = 0x5b8000 := rfl
  have hTH : S54_TAB_HI = 0xddf000 := rfl
  have hSP : S54_SP_F = 0xfffca0 := rfl
  have hs : ∀ i, Tab.sa i = 0x110000 + 32 * i := fun _ => rfl
  have hst2 : st % 2 < 2 := Nat.mod_lt _ (by omega)
  have hcN : (s54T nds).Nd c := ⟨by omega, by change c < 2 * 412; omega⟩
  have hdN : (s54T nds).Nd d := ⟨by omega, by change d < 2 * 412; omega⟩
  have hcd : c ≠ d := by omega
  have hxor : c ^^^ 1 = d := by
    have a1 : (c ^^^ 1) / 2 = c / 2 := by rw [Nat.xor_div_two]; simp
    have a2 : (c ^^^ 1) % 2 = (c + 1) % 2 := Nat.xor_mod_two_eq
    omega
  have hlg : d.log2 = c.log2 := by rw [hc, hd, log2_kid54 h1 hst2, log2_kid54 h1 (Nat.mod_lt _ (by omega))]
  have hlgp : c.log2 = p.log2 + 1 := by rw [hc, log2_kid54 h1 hst2]
  have cp : c / 2 = p := by omega
  obtain ⟨rP, lg1, lg10, -, -⟩ := s54_nodeRow (i := c) ⟨by omega, by omega⟩
  obtain ⟨eb1, e8, e0, eB⟩ := s54_eb_ok nds hcN
  obtain ⟨ebD1, eD8, eD0, eDB⟩ := s54_eb_ok nds hdN
  obtain ⟨lb1, l8, lL, lH⟩ := s54_lb_ok nds hcN
  obtain ⟨lbD1, lD8, lDL, lDH⟩ := s54_lb_ok nds hdN
  obtain ⟨m1, mA, mX, m20, mW⟩ := s54_mod_ok nds hcN
  obtain ⟨rc1, rc2, -, rc4⟩ := s54_room_le nds hcN
  obtain ⟨rd1, rd2, -, rd4⟩ := s54_room_le nds hdN
  have btc : (s54T nds).bt c = s54Mod c := rfl
  have btd : s54Mod d = s54Mod c := by rw [← hxor]; exact mX
  have shd : s54Sh d = s54Sh c := by unfold s54Sh; rw [hlg]
  set m := s54Mod c with hm
  obtain ⟨r8, r9⟩ := hA
  have rowc : (s54T nds).row c = (s54T nds).row p + 64 := by unfold Tab.row; rw [hlgp]; ring
  have rB := rowB nds (i := c) (by omega) (by omega)
  have rowv : (s54T nds).row c = 0xfffd30 + 64 * c.log2 := rfl
  -- the row words
  have W : ∀ k < 8, k ≠ 6 → s.getMem (s.getReg .x9 + BitVec.ofNat 64 (8 * k)) = (s54T nds).w c.log2 k := fun k hk h6 => by
    rw [r9, ad8]; exact lz_rowT hE (by omega) (by omega) hk h6
  have W0 : s.getMem (s.getReg .x9) = (s54T nds).w c.log2 0 := by
    have := W 0 (by omega) (by omega); rwa [show (BitVec.ofNat 64 (8 * 0) : Word) = 0#64 from rfl, BitVec.add_zero] at this
  have Wk : ∀ k < 8, k ≠ 6 → ∀ q : Word, q = BitVec.ofNat 64 (8 * k) → s.getMem (s.getReg .x9 + q) = (s54T nds).w c.log2 k :=
    fun k hk h6 q hq => hq ▸ W k hk h6
  -- the entry
  set v := (es.getD j default).v with hv
  obtain ⟨⟨V0, V1, V2⟩, -, -, -⟩ := hN.ents j hj
  have hx : v.toNat % m < m := Nat.mod_lt _ (by omega)
  set x := v.toNat % m with hxd
  obtain ⟨BW, BC⟩ := hN.bk x hx
  obtain ⟨DW, DC⟩ := hD.bk x (by rw [show (s54T nds).bt d = s54Mod d from rfl, btd]; exact hx)
  set l := inResidue m es (List.range j) x with hl
  set ps := inResidue m es' (List.range rd) x with hps
  replace BW : s.getMem (BitVec.ofNat 64 ((s54T nds).lb c + 8 * x)) = BitVec.ofNat 64 (hd1 l + 2 ^ 32 * hd1 l.reverse) := BW
  replace BC : Chain 32 s ((s54T nds).eb c) l := BC
  rw [show (s54T nds).bt d = m from btd, ← hps] at DW DC
  have lL : ∀ k ∈ l, k < j := fun k hk => List.mem_range.mp (List.mem_filter.mp hk).1
  have psL : ∀ k ∈ ps, k < rd := fun k hk => List.mem_range.mp (List.mem_filter.mp hk).1
  have hNl := hN.le
  have hNr := hN.room
  have hDr := hD.room
  have hDl := hD.le
  have dl1 := lz_hd1_le (n := j) lL
  have dl2 := lz_hd1_le (l := l.reverse) (n := j) (fun k hk => lL k (List.mem_reverse.mp hk))
  have dp1 := lz_hd1_le (n := rd) psL
  have dp2 := lz_hd1_le (l := ps.reverse) (n := rd) (fun k hk => psL k (List.mem_reverse.mp hk))
  -- separation of the two children
  have sepE := lz_sep_rng (nds := nds) (i := c) (j := d) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hcd
    (x := (s54T nds).eb c) (y := (s54T nds).eb c + 24 * (s54T nds).room c) (x' := (s54T nds).eb d) (y' := (s54T nds).eb d + 24 * (s54T nds).room d)
    (fun a a1 a2 => Or.inr ⟨hcN, Or.inl ⟨a1, a2⟩⟩) (fun a a1 a2 => Or.inr ⟨hdN, Or.inl ⟨a1, a2⟩⟩) (by omega) (by omega)
  have sepL := lz_sep_rng (nds := nds) (i := c) (j := d) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hcd
    (x := (s54T nds).lb c) (y := (s54T nds).lb c + 8 * s54Alloc c) (x' := (s54T nds).lb d) (y' := (s54T nds).lb d + 8 * s54Alloc d)
    (fun a a1 a2 => Or.inr ⟨hcN, Or.inr (Or.inl ⟨a1, a2⟩)⟩) (fun a a1 a2 => Or.inr ⟨hdN, Or.inr (Or.inl ⟨a1, a2⟩)⟩)
    (by have := Nat.two_pow_pos (s54Sh c - 3); unfold s54Alloc; omega) (by have := Nat.two_pow_pos (s54Sh d - 3); unfold s54Alloc; omega)
  have aD : s54Alloc d = s54Alloc c := by unfold s54Alloc; rw [shd]
  rw [aD] at sepL lDH
  have hmk : c < 206 → s.getMem (s.getReg .x9 + 24#64) = BitVec.ofNat 64 (m + (if c < 206 then 2 ^ 64 % m else 0) * 2 ^ 32) ∧
      (if c < 206 then 2 ^ 64 % m else 0) = 2 ^ 64 % m := by
    intro hlt
    have hm' : m = mMod 3 c.log2 := by rw [hm]; unfold s54Mod; rw [if_pos hlt]
    have h64 := pow64_mod c.log2 (by have := (Nat.log2_lt (by omega)).mpr (show c < 2 ^ 8 by omega); omega)
    rw [← hm'] at h64
    refine ⟨?_, by rw [if_pos hlt]⟩
    rw [Wk 3 (by omega) (by omega) _ rfl, mW hlt, if_pos hlt, h64]
    split_ifs <;> rfl
  -- the call
  have R := s54_ms_read_safe s hpc c j ((s54T nds).eb c) ((s54T nds).lb c) ((s54T nds).lb d) m
    (if c < 206 then 2 ^ 64 % m else 0) (s54Sh c) st n (hd1 ps) v (by omega) (by omega) (by omega) m1 m20
    (by split_ifs <;> [exact Nat.mod_lt _ (by omega); omega]) rP.sh_hi hst64
    r8 hE.s2 hE.s6 hE.s7 r10 (by rw [hE.sp, tn (by omega)]; omega) (by rw [hE.sp, tn (by omega)]; omega) (by rw [hE.sp, tn (by omega)]; omega)
    (by rw [r9, tn (by omega), rowv]; omega) (by rw [r9, tn (by omega)]; omega) (by rw [r9, tn (by omega), rowv]; omega)
    (fun idx hidx => by
      rw [r9, hE.sp, ad8, ad8, ad8]
      exact ⟨ne' (by omega) (by omega) (by omega), ne' (by omega) (by omega) (by omega)⟩)
    (by rw [Wk 1 (by omega) (by omega) _ rfl, W0]; exact eb1)
    hmk
    (fun hge => by rw [hm]; unfold s54Mod; rw [if_neg (by omega)])
    (by rw [Wk 5 (by omega) (by omega) _ rfl]; unfold s54Sh s54N; rw [w_ne6 nds (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq])
    (by rw [Wk 4 (by omega) (by omega) _ rfl]; exact lb1)
    (by rw [Wk 4 (by omega) (by omega) _ rfl, hxor, ← shd, ← hlg]; exact lbD1)
    e8 (by omega) l8 (by have := mA; omega) lD8 (by have := mA; omega)
    ⟨by rw [cp]; omega, by rw [cp]; omega, by rw [cp]; omega⟩
    (by rcases sepL with h | h <;> [left; right] <;> omega)
    V0 V1 V2
    ⟨hd1 l, hd1 l.reverse, by omega, by omega, by rw [BW, Nat.mul_comm], fun _ => ⟨by omega, by omega, by omega⟩⟩
    ⟨hd1 ps.reverse, by omega, by omega, by rw [DW, Nat.mul_comm]⟩
    (by rw [cp]; exact hn) (by rw [cp]; exact hst)
  dsimp only at R
  obtain ⟨t, kst, cyc, hk75, -, run, pc, t8, t9, t24, t25, mP8, mP16, mP24, bw, fz, regs, mo⟩ := R
  rw [hE.sp, tn (by omega)] at mo
  have htl : (s.getMem (BitVec.ofNat 64 ((s54T nds).lb c + 8 * x))).toNat / 2 ^ 32 = hd1 l.reverse := by
    rw [BW, bv_ofNat_toNat_of_lt (by omega)]; omega
  rw [htl] at bw fz mo
  have hF : (s54T nds).F = 0xfffca0 := rfl
  have keepA : ∀ a, a < MEMORY_BYTES → ¬ (0xfffca0 + 112 ≤ a ∧ a < 0xfffca0 + 144) → (a < Tab.sa p + 8 ∨ Tab.sa p + 32 ≤ a) →
      (a < (s54T nds).lb c + 8 * x ∨ (s54T nds).lb c + 8 * x + 8 ≤ a) →
      (0 < hd1 l.reverse → a < (s54T nds).eb c + 24 * (hd1 l.reverse - 1) + 16 ∨ (s54T nds).eb c + 24 * (hd1 l.reverse - 1) + 24 ≤ a) →
      t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
    intro a ha h0 h2 h3 h4
    apply bOut mo ha
    intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl) | hr
    · dsimp only; omega
    · rw [hs, ← cp] at h2; omega
    · exact h3
    · split_ifs at hr with hz
      · rw [List.mem_singleton.mp hr]; exact h4 hz
      · simp at hr
  have keepC : ∀ a, a < MEMORY_BYTES → ¬ (0xfffca0 + 112 ≤ a ∧ a < 0xfffca0 + 144) → ¬ (S54Own (s54T nds) c a ∧ ¬ (Tab.sa c ≤ a ∧ a < Tab.sa c + 32)) →
      ¬ (Tab.sa p + 8 ≤ a ∧ a < Tab.sa p + 32) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
    intro a ha h0 h1 h2
    refine keepA a ha h0 (by omega) ?_ ?_
    · by_contra k
      exact h1 ⟨Or.inr ⟨hcN, Or.inr (Or.inl ⟨by omega, by have := mA; omega⟩)⟩, by rw [hs]; omega⟩
    · intro hz; by_contra k
      exact h1 ⟨Or.inr ⟨hcN, Or.inl ⟨by omega, by omega⟩⟩, by rw [hs]; omega⟩
  have ownD : ∀ a, S54Own (s54T nds) d a → ¬ (Tab.sa d + 8 ≤ a ∧ a < Tab.sa d + 32) →
      t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ho _ => by
    have sc := s54Own_scr nds (by omega) ho
    refine keepC a sc.2 (fun h => sc.1 (Or.inr (by rw [hF]; exact h))) (fun ⟨hoc, _⟩ => hcd (s54T_sep nds c d a (by omega) (by omega) (by omega) (by omega) hoc ho)) fun k => ?_
    have := s54T_sep nds p d a (by omega) (by omega) (by omega) (by omega) (Or.inl ⟨by omega, by omega⟩) ho
    omega
  have hjL : j ∉ List.range j := by simp
  have hLL : ∀ k ∈ List.range j, k < es.length := fun k hk => by have := List.mem_range.mp hk; omega
  have LN : LnkM 32 ((s54T nds).lb c) ((s54T nds).eb c) m es.length j x l s t := by
    rcases List.eq_nil_or_concat l with hl0 | ⟨l', z, hlz⟩
    · rw [hl0] at bw fz keepA
      have keep : ∀ a, (s54T nds).eb c ≤ a → a < S54_TAB_HI → (a < (s54T nds).lb c + 8 * x ∨ (s54T nds).lb c + 8 * x + 8 ≤ a) →
          t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a h1 h2 h3 =>
        keepA a (by omega) (by omega) (by rw [hs]; omega) h3 (by simp [hd1])
      refine ⟨?_, fun y hy hne => keep _ (by omega) (by omega) (by omega), fun k hk => keep _ (by omega) (by omega) (by omega),
        fun k hk => keep _ (by omega) (by omega) (by omega), fun k hk => ?_⟩
      · rw [bw, if_pos (by rfl), hl0]; congr 1; simp only [List.nil_append, hd1]; ring
      · rw [hl0]; simp only [List.getLast?_nil, reduceCtorEq, ↓reduceIte, Nat.add_zero]
        unfold Sr.lw; rw [keep _ (by omega) (by omega) (by omega)]
    · rw [List.concat_eq_append] at hlz
      have rz : hd1 l.reverse = z + 1 := by rw [hlz, List.reverse_append]; rfl
      rw [rz] at bw fz keepA
      have hz : z < j := lL z (by rw [hlz]; simp)
      rw [if_neg (by omega)] at bw
      have fz := fz (by omega)
      rw [Nat.add_sub_cancel] at fz keepA
      have keep : ∀ a, (s54T nds).eb c ≤ a → a < S54_TAB_HI → (a < (s54T nds).lb c + 8 * x ∨ (s54T nds).lb c + 8 * x + 8 ≤ a) →
          (a < (s54T nds).eb c + 24 * z + 16 ∨ (s54T nds).eb c + 24 * z + 24 ≤ a) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) :=
        fun a h1 h2 h3 h4 => keepA a (by omega) (by omega) (by rw [hs]; omega) h3 (fun _ => h4)
      have hh : hd1 (l ++ [j]) = hd1 l := by rw [hlz]; cases l' <;> rfl
      have z0 : fld 32 s ((s54T nds).eb c) z = 0 := last0 BC (by rw [hlz]; simp)
      refine ⟨?_, fun y hy hne => keep _ (by omega) (by omega) (by omega) (by omega), fun k hk => keep _ (by omega) (by omega) (by omega) (by omega),
        fun k hk => keep _ (by omega) (by omega) (by omega) (by omega), fun k hk => ?_⟩
      · rw [bw, BW, bv_ofNat_toNat_of_lt (by omega), hh]; congr 1; omega
      · rw [hlz, List.getLast?_append, List.getLast?_singleton, Option.some_or]
        by_cases cz : z = k
        · subst cz
          rw [if_pos rfl]; unfold Sr.lw
          rw [fz]
          exact or_fld (Or.inl rfl) (by omega) z0
        · rw [if_neg (fun e => cz (Option.some.inj e)), Nat.add_zero]; unfold Sr.lw
          rw [keep _ (by omega) (by omega) (by omega) (by omega)]
  have S := LnkM.spec (L := List.range j) (by omega) LN (Or.inl rfl) hN.ents (by omega) hj hLL List.nodup_range hjL (hN.nx j hj le_rfl) hN.bk
  have cntc : t.getMem (BitVec.ofNat 64 (Tab.sa c)) = s.getMem (BitVec.ofNat 64 (Tab.sa c)) :=
    keepA _ (by rw [hs]; omega) (by rw [hs]; omega) (by rw [hs, hs]; omega) (by rw [hs]; omega) (fun _ => by rw [hs]; omega)
  have hND := hD.frameW hdN ownD
  refine ⟨t, kst, cyc, hk75, run, pc, ⟨⟨by rw [t8, cp], ?_⟩, by rw [t24, hs, cp], t25⟩, ?_, hND, ?_, ?_, regs, keepC, ?_⟩
  · rw [t9, r9, rowc, ← ad8]; exact BitVec.add_sub_cancel _ _
  · refine ⟨cntc.trans hN.cnt, hN.room, by omega, S.1, fun k hk hk' => ?_, fun k hk => ?_, ?_⟩
    · rw [S.2.2.2 k hk (by simp; omega)]; exact hN.nx k hk (by omega)
    · rw [S.2.2.1 48 (Or.inr rfl) (by decide) k hk]; exact hN.us k hk
    · rw [List.range_succ]; exact S.2.1
  · rw [hs, ← cp]; exact mP8
  · refine ⟨j, ps, rfl, by rw [hs, ← cp]; exact mP16, by rw [hs, ← cp]; exact mP24, ?_⟩
    have hd' : 2 * p + (st + 1) % 2 = d := hd.symm
    rw [hd']
    refine DC.congr fun k hk => ?_
    have hk' : k < rd := psL k hk
    unfold fld Sr.lw
    rw [ownD _ (Or.inr ⟨hdN, Or.inl ⟨by omega, by have := hD.le; have := hD.room; omega⟩⟩) (by rw [hs]; omega)]
  · intro a ha
    apply mo a
    intro r hr
    have w1 := ha (0x110000, S54_TAB_HI) (by simp)
    have w2 := ha ((s54T nds).F + 112, (s54T nds).F + 144) (by simp)
    dsimp only at w1 w2; rw [hF] at w2
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl) | hr
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; have := mA; omega
    · split_ifs at hr with hz
      · rw [List.mem_singleton.mp hr]; dsimp only; omega
      · simp at hr

end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch



set_option Elab.async false

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolfCandidate.S2769.Top

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Lazy phase: `m1_put` (ms 32–35) -/

theorem lz_dec_val {n : Nat} (h : n + 1 < 2 ^ 64) : BitVec.ofNat 64 (n + 1) + 18446744073709551615#64 = BitVec.ofNat 64 n := by
  rw [← ad8 n 1, BitVec.add_assoc, show (BitVec.ofNat 64 1 + 18446744073709551615#64) = 0#64 from rfl, BitVec.add_zero]

/-- Frame of `SEnv` for a step that writes only the node table and the stack scratch. -/
theorem SEnv.frameT {nds : List (List Node)} {s t : MachineState} (h : SEnv nds s)
    (hr : ∀ r ∈ envRegs, t.getReg r = s.getReg r)
    (hm : ∀ a, a < MEMORY_BYTES → (a < 0x110000 ∨ S54_TAB_HI ≤ a) → ¬ (0xfffca0 + 112 ≤ a ∧ a < 0xfffca0 + 144) →
      t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) : SEnv nds t :=
  h.frameB hr fun a ha h' => hm a ha (by have : S54_TAB_HI = 0xddf000 := rfl; omega) (by omega)

theorem rpA {cl : List Reg} {s t : MachineState} (h : RegsPreserved cl s t) (hc : ∀ r ∈ cl, r ∈ allClob := by decide) :
    RegsPreserved allClob s t := h.mono hc

theorem lz_wait_same {T : Tab} {u v : MachineState} {i st : Nat} {q : List (Nat × Nat)} (h : ∀ a, v.getMem a = u.getMem a)
    (hw : WaitAt T u i st q) : WaitAt T v i st q := by
  obtain ⟨y, ps, w1, w2, w3, w4⟩ := hw
  exact ⟨y, ps, w1, (h _).trans w2, (h _).trans w3, w4.congr fun k _ => by unfold fld Sr.lw; rw [h]⟩

set_option maxHeartbeats 4000000 in
theorem lz_put {nds : List (List Node)} {s : MachineState} (hpc : s.pc = ad MB 32) (hE : SEnv nds s)
    {p c d st rd n : Nat} {es ds : List PEnt} {e : PEnt} (h1 : 1 ≤ p) (h2 : p < 412) (hc : c = 2 * p + st % 2) (hd : d = 2 * p + (st + 1) % 2)
    (hA : AtS (s54T nds) s c es.length) (r10 : s.getReg .x10 = nodeLo0 e.v) (r11 : s.getReg .x11 = nodeLo1 e.v) (hv : nodeHiBit e.v = 0)
    (r12 : s.getReg .x12 = BitVec.ofNat 64 (e.li + 2 ^ 16 * e.ri)) (l0 : e.li < 2 ^ 16) (l1 : e.ri < 2 ^ 16)
    (hlt : es.length < (s54T nds).room c)
    (hN : S54NodeL (s54T nds) s c es.length es) (hD : S54NodeL (s54T nds) s d rd ds)
    (hn : s.getMem (BitVec.ofNat 64 (Tab.sa p)) = BitVec.ofNat 64 n) (hst : s.getMem (BitVec.ofNat 64 (Tab.sa p + 8)) = BitVec.ofNat 64 st)
    (hst64 : st + 1 < 2 ^ 64) :
    ∃ t k cyc, k ≤ 91 ∧ SafeSteps s54KgImage s k cyc t ∧ t.pc = ad MB 17 ∧ SEnv nds t ∧ AtS (s54T nds) t p n ∧
      S54NodeL (s54T nds) t c (es.length + 1) (es ++ [e]) ∧ S54NodeL (s54T nds) t d rd ds ∧
      t.getMem (BitVec.ofNat 64 (Tab.sa p + 8)) = BitVec.ofNat 64 (st + 1) ∧
      WaitAt (s54T nds) t p (st + 1) ((inResidue ((s54T nds).bt c) ds (List.range rd) (e.v.toNat % (s54T nds).bt c)).map
        fun k => if (st + 1) % 2 = 1 then (es.length, k) else (k, es.length)) ∧
      (∀ a, a < MEMORY_BYTES → ¬ (0xfffca0 + 112 ≤ a ∧ a < 0xfffca0 + 144) →
        ¬ (S54Own (s54T nds) c a ∧ ¬ (Tab.sa c + 8 ≤ a ∧ a < Tab.sa c + 32)) →
        ¬ (Tab.sa p + 8 ≤ a ∧ a < Tab.sa p + 32) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) ∧
      RegsPreserved allClob s t ∧ MemEqOutside (S54Wr (s54T nds)) s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hEH : S54_ENT_HI = 0x58c000 := rfl
  have hTH : S54_TAB_HI = 0xddf000 := rfl
  have hs : ∀ i, Tab.sa i = 0x110000 + 32 * i := fun _ => rfl
  have hcN : (s54T nds).Nd c := ⟨by omega, by change c < 2 * 412; omega⟩
  have hdN : (s54T nds).Nd d := ⟨by omega, by change d < 2 * 412; omega⟩
  obtain ⟨eb1, e8, e0, eB⟩ := s54_eb_ok nds hcN
  have hr1 := hN.room
  have hrc := (s54_room_le nds hcN).1
  -- call `ms_append`
  obtain ⟨s1, run1, pc1, ra1, rg1, m1⟩ := bcall (k := 32) (w := 0x674000ef#32) (off := 1652#21) (tgt := S54_PC_ms_append)
    (by decide) (by decide) rfl (by decide) s hpc
  have E1 := hE.keepC rg1 (by decide) m1
  obtain ⟨⟨a8, a9⟩, a24, a25⟩ := hA
  have A1 : AtS (s54T nds) s1 c es.length :=
    ⟨⟨(rg1 _ (by decide)).trans a8, (rg1 _ (by decide)).trans a9⟩, (rg1 _ (by decide)).trans a24, (rg1 _ (by decide)).trans a25⟩
  have N1 := hN.frameZ hcN fun a _ => m1 _
  obtain ⟨s2, run2, pc2, A2, N2, rg2, mo2⟩ := lz_app pc1 E1 hcN A1 N1 hlt ((rg1 _ (by decide)).trans r10) ((rg1 _ (by decide)).trans r11) hv
    ((rg1 _ (by decide)).trans r12) l0 l1
  have k2 : ∀ a, a < MEMORY_BYTES → (a < (s54T nds).eb c + 24 * es.length ∨ (s54T nds).eb c + 24 * (es.length + 1) ≤ a) →
      (a < Tab.sa c ∨ Tab.sa c + 8 ≤ a) → s2.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h h' =>
    (bOut mo2 ha fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact h
      · exact h').trans (m1 _)
  have E2 := E1.frameT (fun r hr => rg2 r (by revert hr r; decide)) fun a ha h h' =>
    (bOut mo2 ha fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · dsimp only; omega
      · dsimp only; rw [hs]; omega)
  -- `addi a0, s9, -1`
  obtain ⟨s3, ⟨run3, pc3, rg3, m3⟩, x3⟩ := lz_dec s2 (by rw [pc2]; exact ra1)
  obtain ⟨⟨b8, b9⟩, b24, b25⟩ := A2
  -- call `ms_read`
  obtain ⟨s4, run4, pc4, ra4, rg4, m4⟩ := bcall (k := 34) (w := 0xf5000ef#32) (off := 2292#21) (tgt := S54_PC_ms_read)
    (by decide) (by decide) rfl (by decide) s3 pc3
  have m34 : ∀ a, s4.getMem a = s2.getMem a := fun a => (m4 a).trans (m3 a)
  have E4 := E2.keepC (cl := [.x10, .x1]) (rg3.trans rg4 (fun r h => by simp only [List.mem_singleton] at h; subst h; decide) (fun r h => by simp only [List.mem_singleton] at h; subst h; decide)) (by decide) m34
  have N4 := N2.frameZ hcN fun a _ => m34 _
  have D4 := (hD.frameZ hdN fun a ho => by
    have sc := s54Own_scr nds (by omega) ho
    have : ¬ S54Own (s54T nds) c a := fun hoc => by
      have := s54T_sep nds c d a (by omega) (by omega) (by omega) (by omega) hoc ho; omega
    exact k2 a sc.2 (by by_contra k; exact this (Or.inr ⟨hcN, Or.inl ⟨by omega, by omega⟩⟩))
      (by by_contra k; exact this (Or.inl ⟨by omega, by omega⟩))).frameZ hdN fun a _ => m34 _
  have spn : ∀ k, k < 32 → s4.getMem (BitVec.ofNat 64 (Tab.sa p + k)) = s.getMem (BitVec.ofNat 64 (Tab.sa p + k)) := fun k hk =>
    (m34 _).trans (k2 _ (by rw [hs]; omega) (by rw [hs]; omega) (by rw [hs, hs]; omega))
  have rd4 : ∀ r, r ≠ .x10 → r ≠ .x1 → s4.getReg r = s2.getReg r := fun r h h' =>
    (rg4 r (by simp; exact h')).trans (rg3 r (by simp; exact h))
  obtain ⟨s5, k5, c5, hk5, run5, pc5, A5, N5, D5, st5, W5, rg5, fr5, mo5⟩ := lz_read pc4 E4 h1 (by omega) hc hd
    (j := es.length) (rd := rd) (n := n) (st := st)
    ⟨(rd4 _ (by decide) (by decide)).trans b8, (rd4 _ (by decide) (by decide)).trans b9⟩
    (by rw [rg4 _ (by decide), x3, b25]; exact lz_dec_val (by omega))
    (by have := spn 0 (by omega); rw [Nat.add_zero] at this; rw [this]; exact hn) (by rw [spn 8 (by omega)]; exact hst) hst64
    N4 (by simp) D4
  obtain ⟨s6, ⟨run6, pc6, rg6, m6⟩⟩ := lz_jumpK s5 (by rw [pc5]; exact ra4)
  have gl : (es ++ [e]).getD es.length default = e := by rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; rfl
  rw [gl] at W5
  refine ⟨s6, 1 + 12 + 1 + 1 + k5 + 1, 1 + 18 + 1 + 1 + c5 + 1, by omega,
    ((((run1.trans run2).trans run3).trans run4).trans run5).trans run6, pc6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (E4.frameT (fun r hr => rg5 r (by revert hr r; decide)) fun a ha h h' => fr5 a ha h' ?_ ?_).keepC rg6 (by decide) m6
    · rintro ⟨ho, -⟩; have := s54Own_range nds (by omega) ho; omega
    · rw [hs]; omega
  · obtain ⟨⟨c8, c9⟩, c24, c25⟩ := A5
    exact ⟨⟨(rg6 _ (by decide)).trans c8, (rg6 _ (by decide)).trans c9⟩, (rg6 _ (by decide)).trans c24, (rg6 _ (by decide)).trans c25⟩
  · exact N5.frameZ hcN fun a _ => m6 _
  · exact D5.frameZ hdN fun a _ => m6 _
  · rw [m6]; exact st5
  · exact lz_wait_same m6 W5
  · intro a ha h0 hO hP
    rw [m6, fr5 a ha h0 (fun ⟨o, k⟩ => hO ⟨o, fun k' => k ⟨by omega, k'.2⟩⟩) hP, m34]
    refine k2 a ha ?_ ?_
    · by_contra k; exact hO ⟨Or.inr ⟨hcN, Or.inl ⟨by omega, by omega⟩⟩, by rw [hs]; omega⟩
    · by_contra k; exact hO ⟨Or.inl ⟨by omega, by omega⟩, by omega⟩
  · exact ((((rpA rg1).trans (rpA rg2) (fun _ h => h) (fun _ h => h)).trans (rpA rg3) (fun _ h => h) (fun _ h => h)).trans
      (rpA rg4) (fun _ h => h) (fun _ h => h)).trans ((rpA rg5).trans (rpA rg6) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
  · intro a ha
    have w1 := ha (0x110000, S54_TAB_HI) (by simp)
    dsimp only at w1
    rw [m6, mo5 a ha, m34, mo2 a (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · dsimp only; omega
      · dsimp only; rw [hs]; omega), m1]

end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch



set_option Elab.async false

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolfCandidate.S2769.Top

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Lazy phase: `m1_pair` (ms 25–29) -/

theorem lz_wc0 {b : Nat} {hb : 1 ≤ b} {kind layer w i1 i2 st : Nat} {ns : List Node} (h : BitVec.ofNat 64 w = 0#64) :
    wireCircuit b hb kind layer w i1 i2 st ns = wireCircuit b hb kind layer 0 i1 i2 st ns := by
  unfold wireCircuit; simp only [h]

theorem lz_w6 (nds : List (List Node)) {d : Nat} (hd : d ≠ 9) : (s54T nds).w d 6 = s54W d 6 := by
  show (if d = 9 ∧ 6 = 6 then _ else _) = _
  rw [if_neg]; omega

/-- `SEnv` after a step that may write `0x1000..0x1060` but restores the zero words. -/
theorem SEnv.frameN {nds : List (List Node)} {s t : MachineState} (h : SEnv nds s)
    (hr : ∀ r ∈ envRegs, t.getReg r = s.getReg r)
    (hm : ∀ a, a < MEMORY_BYTES → (0x70000 ≤ a ∧ a < 511488 ∧ a % 128 ≠ 0 ∨ 0xfffd30 ≤ a) →
      t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a))
    (z8 : t.getMem 0x1008#64 = 0#64) (z48 : t.getMem 0x1030#64 = 0#64) (z56 : t.getMem 0x1038#64 = 0#64) : SEnv nds t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  refine ⟨(hr _ (by decide)).trans h.sp, (hr _ (by decide)).trans h.gp, (hr _ (by decide)).trans h.s2,
   (hr _ (by decide)).trans h.s3, (hr _ (by decide)).trans h.s4, (hr _ (by decide)).trans h.s5,
   (hr _ (by decide)).trans h.s6, (hr _ (by decide)).trans h.s7, fun i hi => ?_,
   TipStaged128.frame h.stg fun a a1 a2 a3 => hm a (by omega) (Or.inl ⟨a1, a2, a3⟩), z8, z48, z56⟩
  have := h.tab i hi
  rw [show (0xfffd30#64 : Word) = BitVec.ofNat 64 0xfffd30 from rfl, ad8] at this ⊢
  rw [hm _ (by omega) (Or.inr (by omega))]; exact this

/-- `jal ms_pair` and the root test: the waiting pair in a0, a1. -/
theorem lz_pload {nds : List (List Node)} {s : MachineState} (hpc : s.pc = ad MB 25) (hE : SEnv nds s)
    {i st n : Nat} {p : Nat × Nat} {q : List (Nat × Nat)} (h1 : 1 ≤ i) (h2 : i < 412) (hA : AtS (s54T nds) s i n)
    (hst : s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st) (hst64 : st < 2 ^ 64)
    (hW : WaitAt (s54T nds) s i st (p :: q)) (hp1 : p.1 < 2 ^ 16) (hp2 : p.2 < 2 ^ 16) :
    ∃ t k, k ≤ 13 ∧ SafeSteps s54KgImage s k k t ∧ t.pc = ad MB (if i = 1 then 36 else 28) ∧
      t.getReg .x10 = BitVec.ofNat 64 p.1 ∧ t.getReg .x11 = BitVec.ofNat 64 p.2 ∧
      RegsPreserved [.x1, .x5, .x6, .x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hV : VM_LO = 0xf80000 := rfl
  have hs : Tab.sa i = 0x110000 + 32 * i := rfl
  obtain ⟨e, j, ps, hp, hq, w16, w24, -, -⟩ := hW.cons
  obtain ⟨s1, run1, pc1, ra1, rg1, m1⟩ := bcall (k := 25) (w := 0xb1000ef#32) (off := 2224#21) (tgt := S54_PC_ms_pair)
    (by decide) (by decide) rfl (by decide) s hpc
  have x24 : s1.getReg .x24 = BitVec.ofNat 64 (Tab.sa i) := (rg1 _ (by decide)).trans hA.2.1
  have ok : ∀ k, k < 32 → k % 8 = 0 → safeAccessValid (s1.getReg .x24 + BitVec.ofNat 64 k) 8 = true := fun k hk h8 => by
    rw [x24, ad8]; exact ok_lo (by rw [hs]; omega) (by rw [hs]; omega)
  obtain ⟨s2, k2, hk2, run2, pc2, ⟨v10, v11⟩, rg2, m2⟩ := s54_ms_pair_safe s1 pc1 (ok 8 (by omega) rfl) (ok 16 (by omega) rfl) (ok 24 (by omega) rfl)
  rw [ra1] at pc2
  obtain ⟨s3, ⟨run3, pc3, rg3, m3⟩⟩ := lz_branchP s2 pc2
  have x8 : s2.getReg .x8 = BitVec.ofNat 64 i := (rg2 _ (by decide)).trans ((rg1 _ (by decide)).trans hA.1.1)
  have hif : (if s2.getReg .x8 = 1#64 then 36 else 28) = (if i = 1 then 36 else 28) := by
    rw [x8]; by_cases c : i = 1
    · subst c; rfl
    · rw [if_neg (ne' (by omega) (by omega) c), if_neg c]
  rw [hif] at pc3
  have g8 : s1.getMem (s1.getReg .x24 + 8#64) = BitVec.ofNat 64 st := by rw [x24, ad8, m1]; exact hst
  have g16 : s1.getMem (s1.getReg .x24 + 16#64) = BitVec.ofNat 64 e := by rw [x24, ad8, m1]; exact w16
  have g24 : s1.getMem (s1.getReg .x24 + 24#64) = BitVec.ofNat 64 (j + 1) := by rw [x24, ad8, m1]; exact w24
  rw [g8, g16, g24] at v10 v11
  have hj : j < 2 ^ 16 := by split_ifs at hp <;> (rw [hp] at hp1 hp2; dsimp only at hp1 hp2; omega)
  rw [lz_dec_val (by omega)] at v10 v11
  refine ⟨s3, 1 + k2 + 2, by omega, (run1.trans run2).trans run3, pc3, ?_, ?_,
    (rg1.trans rg2 (by decide) (by decide)).trans rg3 (fun _ h => h) (by decide), fun a => (m3 a).trans ((m2 a).trans (m1 a))⟩
  · rw [rg3 _ (by decide), v10]
    by_cases c : st % 2 = 1
    · rw [if_pos c] at hp; rw [hp, if_pos (fun h => by have := (and1_iff st hst64).mp h; omega)]
    · rw [if_neg c] at hp; rw [hp, if_neg (fun h => h ((and1_iff st hst64).mpr (by omega)))]
  · rw [rg3 _ (by decide), v11]
    by_cases c : st % 2 = 1
    · rw [if_pos c] at hp; rw [hp, if_pos (fun h => by have := (and1_iff st hst64).mp h; omega)]
    · rw [if_neg c] at hp; rw [hp, if_neg (fun h => h ((and1_iff st hst64).mpr (by omega)))]

theorem lz_shl1 (n : Nat) (h : n < 2 ^ 62) : BitVec.ofNat 64 n <<< 1 = BitVec.ofNat 64 (2 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq]
  omega

theorem lz_hdr (n : Nat) (h : n < 2 ^ 47) : BitVec.ofNat 64 n <<< 16 = BitVec.ofNat 64 n <<< 16 := rfl

/-- What 16-bit fields can name. -/
theorem chain_lt16 {f : Nat} {s : MachineState} {eb : Nat} : ∀ {l : List Nat}, hd1 l < 2 ^ 16 + 1 → Chain f s eb l → ∀ k ∈ l, k < 2 ^ 16
  | [], _, _, k, hk => absurd hk List.not_mem_nil
  | x :: l, h0, ⟨h1, h2⟩, k, hk => by
    rcases List.mem_cons.mp hk with rfl | hk
    · simp only [hd1] at h0; omega
    · have : fld f s eb x < 2 ^ 16 := Nat.mod_lt _ (by decide)
      exact chain_lt16 (by omega) h2 k hk

theorem lz_nm {l l' : List Reg} (hsub : ∀ x ∈ l, x ∈ l') {r : Reg} (h : r ∉ l') : r ∉ l := fun h' => h (hsub r h')

set_option maxHeartbeats 8000000 in
/-- **`m1_pair` below the root**: hash the waiting pair, then to `m1_put`. -/
theorem lz_pair {nds : List (List Node)} {c : Ctx} (plain : Signer.Plain c) {s : MachineState} (hpc : s.pc = ad MB 25)
    (hE : SEnv nds s) {i st n k x : Nat} {p : Nat × Nat} {q : List (Nat × Nat)} {l r : PSt} (h1 : 2 ≤ i) (h2 : i < 412)
    (hA : AtS (s54T nds) s i n) (hq : IsAsk (c.ask k x 0) ((s54T nds).hdJ i) (s54T nds).x2)
    (hst : s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st) (hst64 : st < 2 ^ 64)
    (hW : WaitAt (s54T nds) s i st (p :: q))
    (hl : EntsAt s ((s54T nds).eb (2 * i)) l.es) (hr : EntsAt s ((s54T nds).eb (2 * i + 1)) r.es)
    (ll : l.es.length ≤ (s54T nds).room (2 * i)) (lr : r.es.length ≤ (s54T nds).room (2 * i + 1))
    (p1 : p.1 < l.es.length) (p2 : p.2 < r.es.length) :
    AmtS s (askP c k x l r p) 80 fun t e _ m => m = 1 ∧ t.pc = ad MB 32 ∧ SEnv nds t ∧ AtS (s54T nds) t i n ∧
      Z.ERegs t e ∧ e.li = p.1 ∧ e.ri = p.2 ∧ WaitAt (s54T nds) t i st q ∧
      LzSame nds (fun a => Tab.sa i + 24 ≤ a ∧ a < Tab.sa i + 32) s t ∧ LzKeep nds s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hV : VM_LO = 0xf80000 := rfl
  have hVH : VM_HI = 0xfc0000 := rfl
  have hEH : S54_ENT_HI = 0x58c000 := rfl
  have hTH : S54_TAB_HI = 0xddf000 := rfl
  have hSP : S54_SP_F = 0xfffca0 := rfl
  have hs : Tab.sa i = 0x110000 + 32 * i := rfl
  have hF : (s54T nds).F = 0xfffca0 := rfl
  have nl : (s54T nds).Nd (2 * i) := ⟨by omega, by change 2 * i < 2 * 412; omega⟩
  have nr : (s54T nds).Nd (2 * i + 1) := ⟨by omega, by change 2 * i + 1 < 2 * 412; omega⟩
  obtain ⟨ebl1, el8, el0, elB⟩ := s54_eb_ok nds nl
  obtain ⟨ebr1, er8, er0, erB⟩ := s54_eb_ok nds nr
  have lg := log2_kid54 (i := i) (e := 0) (by omega) (by omega)
  have lg' := log2_kid54 (i := i) (e := 1) (by omega) (by omega)
  rw [Nat.add_zero] at lg
  have rml := (s54_room_le nds nl).1
  have rmr := (s54_room_le nds nr).1
  have lgi : i.log2 < 9 := by
    have := (Nat.log2_lt (by omega)).mpr (show i < 2 ^ 9 by omega); omega
  rw [lg, w_ne6 nds (by omega), w_ne6 nds (by omega)] at ebl1
  rw [lg', w_ne6 nds (by omega), w_ne6 nds (by omega)] at ebr1
  -- the pair in a0 a1, then `jal ms_next_pair`
  obtain ⟨s1, k1, hk1, run1, pc1, x10, x11, rg1, m1⟩ := lz_pload hpc hE (by omega) h2 hA hst hst64 hW (by omega) (by omega)
  rw [if_neg (by omega)] at pc1
  obtain ⟨s2, run2, pc2, ra2, rg2, m2⟩ := bcall (k := 28) (w := 0xcd000ef#32) (off := 2252#21) (tgt := S54_PC_ms_next_pair)
    (by decide) (by decide) rfl (by decide) s1 pc1
  have rk : ∀ r, r ∉ [Reg.x1, .x5, .x6, .x10, .x11] → s2.getReg r = s.getReg r := fun r hr =>
    (rg2 r (fun h => hr (by simp only [List.mem_singleton] at h; subst h; decide))).trans (rg1 r hr)
  have M2 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  obtain ⟨kind, layer, w, i1, i2, stp, hhd, hw1, hqq⟩ := hq
  have w0 : BitVec.ofNat 64 w = 0#64 := hw1.symm.trans rfl
  have x8 : s2.getReg .x8 = BitVec.ofNat 64 i := (rk _ (by decide)).trans hA.1.1
  have x9 : s2.getReg .x9 = BitVec.ofNat 64 ((s54T nds).row i) := (rk _ (by decide)).trans hA.1.2
  have x24 : s2.getReg .x24 = BitVec.ofNat 64 (Tab.sa i) := (rk _ (by decide)).trans hA.2.1
  have rowv : (s54T nds).row i = 0xfffd30 + 64 * i.log2 := rfl
  have rowk : (s54T nds).row (2 * i) = (s54T nds).row i + 64 := by
    show 0xfffd30 + 64 * (2 * i).log2 = _; rw [lg, rowv]; ring
  have Wk : ∀ j, j < 8 → s2.getMem (s2.getReg .x9 + BitVec.ofNat 64 (64 + 8 * j)) = s54W (i.log2 + 1) j := fun j hj => by
    rw [x9, ad8, M2, ← Nat.add_assoc, ← rowk, rowW54 hE (by omega) (by omega) hj, lg]
  have W0 := Wk 0 (by omega)
  have W1 := Wk 1 (by omega)
  have W6 : s2.getMem (s2.getReg .x9 + 48#64) = s54W i.log2 6 := by
    rw [x9, show (48#64 : Word) = BitVec.ofNat 64 (8 * 6) from rfl, ad8, M2, rowW54 hE (by omega) (by omega) (by omega)]
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at W0 W1
  obtain ⟨⟨L0, L1, LH⟩, -⟩ := hl p.1 p1
  obtain ⟨⟨R0, R1, RH⟩, -⟩ := hr p.2 p2
  have hebL : ((s2.getReg .x8 <<< 1) * s2.getMem (s2.getReg .x9 + 72#64) + s2.getMem (s2.getReg .x9 + 64#64)) +
      BitVec.ofNat 64 p.1 * 24#64 = BitVec.ofNat 64 ((s54T nds).eb (2 * i) + 24 * p.1) := by
    rw [x8, lz_shl1 i (by omega), W0, W1, BitVec.mul_comm, ebl1, ← ad8, BitVec.mul_comm, ← BitVec.ofNat_mul]
  have hebR : ((s2.getReg .x8 <<< 1) * s2.getMem (s2.getReg .x9 + 72#64) + s2.getMem (s2.getReg .x9 + 64#64)) +
      BitVec.ofNat 64 p.2 * 24#64 + s2.getMem (s2.getReg .x9 + 72#64) = BitVec.ofNat 64 ((s54T nds).eb (2 * i + 1) + 24 * p.2) := by
    rw [x8, lz_shl1 i (by omega), W0, W1, ← ad8, ← ebr1, ← ad8 (2 * i) 1, BitVec.mul_add, BitVec.mul_one,
      show BitVec.ofNat 64 (24 * p.2) = BitVec.ofNat 64 p.2 * 24#64 by rw [Nat.mul_comm, BitVec.ofNat_mul]]
    ac_rfl
  have hsp := hE.sp
  rw [← rk _ (by decide)] at hsp
  have okh : ∀ j, j < 10 → safeAccessValid (s2.getReg .x9 + BitVec.ofNat 64 (8 * j)) 8 = true := fun j hj => by
    rw [x9, ad8, rowv]; exact ok_hi (by omega) (by omega) (by omega)
  have H := s54_ms_next_pair_safe s2 pc2 kind layer i1 i2 stp (l.at' p.1) (r.at' p.2) p.1 p.2
    ((s54T nds).eb (2 * i) + 24 * p.1) ((s54T nds).eb (2 * i + 1) + 24 * p.2)
    ((rk _ (by decide)).trans hE.gp) ((rk _ (by decide)).trans hE.s2) ((M2 _).trans hE.z8) ((M2 _).trans hE.z48) ((M2 _).trans hE.z56)
    LH RH ((rg2 _ (by decide)).trans x10) ((rg2 _ (by decide)).trans x11) (by omega) (by omega)
    (by rw [hsp, tn (by omega)]; omega) (by rw [hsp, tn (by omega)]; omega) (by rw [hsp, tn (by omega)]; omega)
    (okh 6 (by omega)) (okh 8 (by omega)) (okh 9 (by omega))
    (fun j hj => by
      rw [x9, hsp, ad8, ad8, ad8, ad8, rowv]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      exact ⟨ne' (by omega) (by omega) (by omega), ne' (by omega) (by omega) (by omega), ne' (by omega) (by omega) (by omega)⟩)
    hebL hebR (by omega) (by omega) (by omega) (by omega)
    (by rw [x24, tn (by omega), hs]; omega) (by rw [x24, tn (by omega), hs]; omega) (by rw [x24, tn (by omega), hs]; omega)
    (by rw [x9, x24, ad8, ad8, rowv, hs]; exact ne' (by omega) (by omega) (by omega))
    (by rw [x24, ad8, hs]; exact ⟨ne' (by omega) (by omega) (by omega), ne' (by omega) (by omega) (by omega)⟩)
    (by rw [x24, ad8, hs]; exact ⟨ne' (by omega) (by omega) (by omega), ne' (by omega) (by omega) (by omega)⟩)
    ((M2 _).trans L0) ((M2 _).trans L1) ((M2 _).trans R0) ((M2 _).trans R1)
    (by rw [x8, W6, ← lz_w6 nds (by omega)]; exact hhd)
  dsimp only at H
  obtain ⟨e0, j0, ps, hp, hqs, w16, w24, fj, cj⟩ := hW.cons
  have g8 : s2.getMem (s2.getReg .x24 + 8#64) = BitVec.ofNat 64 st := by rw [x24, ad8, M2]; exact hst
  have hodd : ((s2.getMem (s2.getReg .x24 + 8#64) &&& 1#64) ≠ 0#64) ↔ st % 2 = 1 := by
    rw [g8]; constructor
    · intro h; by_contra h'; exact h ((and1_iff st hst64).mpr (by omega))
    · intro h h'; have := (and1_iff st hst64).mp h'; omega
  have hnx : ∀ v : Word, v = BitVec.ofNat 64 ((s2.getMem (BitVec.ofNat 64 ((if (s2.getMem (s2.getReg .x24 + 8#64) &&& 1#64) ≠ 0#64
      then (s54T nds).eb (2 * i + 1) + 24 * p.2 else (s54T nds).eb (2 * i) + 24 * p.1) + 16))).toNat / 2 ^ 32 % 2 ^ 16) →
      v = BitVec.ofNat 64 (hd1 ps) := by
    intro v hv
    rw [hv, ← fj]
    by_cases cc : st % 2 = 1
    · rw [if_pos (hodd.mpr cc)]; rw [if_pos cc] at hp; rw [hp]; rw [cc]; unfold fld Sr.lw; rw [M2]
    · rw [if_neg (fun h => cc (hodd.mp h))]; rw [if_neg cc] at hp; rw [hp, show st % 2 = 0 by omega]
      unfold fld Sr.lw; rw [M2]; rfl
  have pl : ∀ k i a, c.finish k i a = pure (merkleNodeOf a, 0) := plain
  have hask : askP c k x l r p = hQuery (wireCircuit 1 le_rfl kind layer 0 i1 i2 stp [l.at' p.1, r.at' p.2]) >>=
      fun a => pure (⟨merkleNodeOf a, p.1, p.2, 0⟩ : PEnt) := by
    simp only [askP, pl, pure_bind, hqq, lz_wc0 w0]
  rw [hask]
  have H' := AmtS.of_run (k1 := 60) (n := 1) (Q := fun t a _ bl => bl = 1 ∧ t.pc = ad MB 29 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧ t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧
      t.getReg .x12 = BitVec.ofNat 64 (p.1 + p.2 * 2 ^ 16) ∧
      t.getMem (BitVec.ofNat 64 (Tab.sa i + 24)) = BitVec.ofNat 64 (hd1 ps) ∧
      t.getMem 0x1008#64 = 0#64 ∧ t.getMem 0x1030#64 = 0#64 ∧ t.getMem 0x1038#64 = 0#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x15, .x16, .x28, .x29] s2 t ∧
      MemEqOutside [(0xfffca0 + 120, 0xfffca0 + 144), (Tab.sa i + 24, Tab.sa i + 32),
        (0x1000, 0x1008), (0x1010, 0x1030), (0x1040, 0x1060)] s2 t) H le_rfl
    (fun t a c ⟨h1, h2, h3, h4, h5, z1, z2, z3, h9, h10, _, _, hb, _⟩ _ => by
      rw [hsp, x24, tn (by omega), tn (by omega)] at h10
      have h5' := hnx _ h5
      rw [x24, ad8] at h5'
      exact ⟨hb, rfl, by rw [h1, ra2], h2, h3, h4, h5', z1, z2, z3, h9, h10⟩)
  refine (AmtS.steps (k1 := 14) (K := 66) (run1.trans run2) (by omega) (AmtS.bind H' (by omega) ?_)).mono (by omega)
    fun _ _ _ _ _ h => h
  rintro s3 a k3 n3 hk3 ⟨hb3, pc3, v10, v11, v12, v24, z1, z2, z3, g3, o3⟩
  obtain ⟨s4, ⟨run4, pc4, rg4, m4⟩⟩ := lz_jumpJ s3 pc3
  refine (AmtS.steps (k1 := 1) (K := 0) run4 le_rfl (AmtS.pure ?_)).mono (by omega) fun _ _ _ _ _ h => h
  have O : ∀ a : Word, (a.toNat < 0xfffca0 + 120 ∨ 0xfffca0 + 144 ≤ a.toNat) → (a.toNat < Tab.sa i + 24 ∨ Tab.sa i + 32 ≤ a.toNat) →
      (a.toNat < 0x1000 ∨ 0x1060 ≤ a.toNat) → s4.getMem a = s.getMem a := fun a h1 h2 h3 => by
    rw [m4, o3 a (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega), M2]
  have On : ∀ a, a < MEMORY_BYTES → (a < 0xfffca0 + 120 ∨ 0xfffca0 + 144 ≤ a) → (a < Tab.sa i + 24 ∨ Tab.sa i + 32 ≤ a) →
      (a < 0x1000 ∨ 0x1060 ≤ a) → s4.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h1 h2 h3 =>
    O _ (by rw [tn ha.le]; exact h1) (by rw [tn ha.le]; exact h2) (by rw [tn ha.le]; exact h3)
  have R4 : ∀ r, r ∉ [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x15, .x16, .x28, .x29] → s4.getReg r = s.getReg r :=
    fun r hr => by
      rw [rg4 r (by simp), g3 r (lz_nm (l' := [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x15, .x16, .x28, .x29]) (by decide) hr),
        rk r (lz_nm (l' := [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x15, .x16, .x28, .x29]) (by decide) hr)]
  refine ⟨by omega, pc4, ?_, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact SEnv.frameN hE (fun r hr => R4 r (by revert hr r; decide))
      (fun a ha h => On a ha (by omega) (by rw [hs]; omega) (by omega)) (by rw [m4]; exact z1) (by rw [m4]; exact z2) (by rw [m4]; exact z3)
  · exact ⟨⟨(R4 _ (by decide)).trans hA.1.1, (R4 _ (by decide)).trans hA.1.2⟩, (R4 _ (by decide)).trans hA.2.1, (R4 _ (by decide)).trans hA.2.2⟩
  · refine ⟨(rg4 _ (by decide)).trans v10, (rg4 _ (by decide)).trans v11, merkle_hiBit_zero (inMerkle_merkleNodeOf a), ?_,
      by dsimp only; omega, by dsimp only; omega⟩
    rw [rg4 _ (by decide), v12, Nat.mul_comm]
  · refine ⟨e0, ps, hqs, (On _ (by rw [hs]; omega) (by omega) (by omega) (by omega)).trans w16, by rw [m4]; exact v24, ?_⟩
    refine cj.congr fun k hk => ?_
    have := chain_lt16 (by have : fld 32 s ((s54T nds).eb (2 * i + st % 2)) j0 < 2 ^ 16 := Nat.mod_lt _ (by decide); rw [fj] at this; omega) cj k hk
    have e2 : (s54T nds).eb (2 * i + st % 2) ≥ 0x190000 ∧ (s54T nds).eb (2 * i + st % 2) + 24 * 2 ^ 16 ≤ S54_TAB_HI := by
      rcases Nat.mod_two_eq_zero_or_one st with h | h <;> simp only [h, Nat.add_zero] <;> constructor <;> omega
    unfold fld Sr.lw
    rw [On _ (by omega) (by omega) (by rw [hs]; omega) (by omega)]
  · intro a ha h0 hnz hA'
    unfold Scr at h0; rw [hF] at h0
    exact On a ha (by omega) (by omega) (by omega)
  · exact fun r hr => R4 r fun h => hr ((by decide : ∀ x ∈ [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x15, .x16, .x28, .x29], x ∈ allClob) r h)
  · intro a ha
    have a0 := ha (0x1000, 0x1060) (by simp)
    have a1 := ha (0x110000, S54_TAB_HI) (by simp)
    have a2 := ha ((s54T nds).F + 112, (s54T nds).F + 144) (by simp)
    dsimp only at a0 a1 a2; rw [hF] at a2
    exact O a (by omega) (by rw [hs]; omega) (by omega)

end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch



set_option Elab.async false

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolfCandidate.S2769.Top

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Lazy phase: `m1_put` in the form of the precedent's `PutS` -/

set_option maxHeartbeats 4000000 in
theorem lz_putS {nds : List (List Node)} {s : MachineState} {p st n : Nat} {e : PEnt} {es ds : List PEnt}
    (hpc : s.pc = ad MB 32) (hE : SEnv nds s) (h1 : 1 ≤ p) (h2 : p < 412)
    (hA : AtS (s54T nds) s (2 * p + st % 2) es.length) (hR : Z.ERegs s e)
    (hlt : es.length < (s54T nds).room (2 * p + st % 2)) (hl : es.length = st / 2) (hd : ds.length = (st + 1) / 2)
    (hN : S54NodeL (s54T nds) s (2 * p + st % 2) es.length es) (hD : S54NodeL (s54T nds) s (2 * p + (st + 1) % 2) ds.length ds)
    (hn : s.getMem (BitVec.ofNat 64 (Tab.sa p)) = BitVec.ofNat 64 n) (hst : s.getMem (BitVec.ofNat 64 (Tab.sa p + 8)) = BitVec.ofNat 64 st)
    (hst64 : st + 1 < 2 ^ 64) :
    ∃ t m k, m ≤ 91 ∧ SafeSteps s54KgImage s m k t ∧ t.pc = ad MB 17 ∧ SEnv nds t ∧ AtS (s54T nds) t p n ∧
      S54NodeL (s54T nds) t (2 * p + st % 2) (es.length + 1) (es ++ [e]) ∧
      t.getMem (BitVec.ofNat 64 (Tab.sa p + 8)) = BitVec.ofNat 64 (st + 1) ∧
      WaitAt (s54T nds) t p (st + 1) (if st % 2 = 0 then newP ((s54T nds).bt (2 * p)) (es ++ [e]) ds st
        else newP ((s54T nds).bt (2 * p)) ds (es ++ [e]) st) ∧
      LzSame nds (fun a => (S54Own (s54T nds) (2 * p + st % 2) a ∧ ¬ (Tab.sa (2 * p + st % 2) + 8 ≤ a ∧ a < Tab.sa (2 * p + st % 2) + 32)) ∨
        (Tab.sa p + 8 ≤ a ∧ a < Tab.sa p + 32)) s t ∧ LzKeep nds s t := by
  obtain ⟨r10, r11, hv, r12, l0, l1⟩ := hR
  obtain ⟨t, k, cyc, hk, run, pc, E, A, N, -, st1, W, fr, rg, mo⟩ := lz_put hpc hE h1 h2 rfl rfl hA r10 r11 hv r12 l0 l1 hlt hN hD hn hst hst64
  refine ⟨t, k, cyc, hk, run, pc, E, A, N, st1, ?_, fun a ha h0 _ hA' => fr a ha (fun h => h0 (Or.inr h)) (fun h => hA' (Or.inl h)) (fun h => hA' (Or.inr h)), rg, mo⟩
  have hcN : (s54T nds).Nd (2 * p + st % 2) := ⟨by omega, by change _ < 2 * 412; omega⟩
  have btc : (s54T nds).bt (2 * p + st % 2) = (s54T nds).bt (2 * p) := by
    rcases Nat.mod_two_eq_zero_or_one st with h | h
    · rw [h]; rfl
    · rw [h]
      have hx : (2 * p) ^^^ 1 = 2 * p + 1 := by
        have a1 : (2 * p ^^^ 1) / 2 = (2 * p) / 2 := by rw [Nat.xor_div_two]; simp
        have a2 : (2 * p ^^^ 1) % 2 = (2 * p + 1) % 2 := Nat.xor_mod_two_eq
        omega
      have := (s54_mod_ok nds (i := 2 * p) ⟨by omega, by change _ < 2 * 412; omega⟩).2.2.1
      rw [hx] at this; exact this
  rw [btc] at W
  rcases Nat.mod_two_eq_zero_or_one st with h | h
  · rw [if_pos h, newP_eq _ _ _ _ (by rw [if_pos h, List.length_append]; simp; omega)]
    simp only [if_pos h]
    rw [List.getD_append_right _ _ _ _ (by omega), show st / 2 - es.length = 0 by omega,
      show min (st / 2) ds.length = ds.length by omega]
    convert W using 2
    · funext k; rw [if_pos (by omega), hl]
    · rfl
  · rw [if_neg (by omega), newP_eq _ _ _ _ (by rw [if_neg (by omega), List.length_append]; simp; omega)]
    simp only [if_neg (show ¬ st % 2 = 0 by omega)]
    rw [List.getD_append_right _ _ _ _ (by omega), show st / 2 - es.length = 0 by omega,
      show min (st / 2 + 1) ds.length = ds.length by omega]
    convert W using 2
    · funext k; rw [if_neg (by omega), hl]
    · rfl

end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch



set_option Elab.async false

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolfCandidate.S2769.Top

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Lazy phase: the control blocks at node level -/

theorem lz_s54N82 : s54N 8 2 = 13 := by decide

theorem lz_capv (nds : List (List Node)) {i : Nat} (h2 : 2 ≤ i) (hi : i < 412) :
    (if i < 206 then s54W i.log2 2 else 13#64).toNat = (s54T nds).cap i := by
  show _ = s54Cap i
  unfold s54Cap
  by_cases c : i < 206
  · rw [if_pos c, if_neg (by omega)]; rfl
  · rw [if_neg c]
    by_cases c' : i < 256
    · rw [if_pos ⟨by omega, c'⟩]; rfl
    · rw [if_neg (by omega)]
      have : i.log2 = 8 := (Nat.log2_eq_iff (by omega)).2 ⟨by omega, by omega⟩
      rw [this, lz_s54N82]; rfl

/-- `jal fix_cap` and `bgeu s9, t0`: the cap test of a join (ms 15–16). -/
theorem lz_capB {nds : List (List Node)} {s : MachineState} (hpc : s.pc = ad MB 15) (hE : SEnv nds s) {i n : Nat}
    (h2 : 2 ≤ i) (hi : i < 412) (hA : AtS (s54T nds) s i n) (hn : n < 2 ^ 64) :
    ∃ t k, k ≤ 6 ∧ SafeSteps s54KgImage s k k t ∧ t.pc = ad MB (if (s54T nds).cap i ≤ n then 79 else 17) ∧
      SEnv nds t ∧ AtS (s54T nds) t i n ∧ RegsPreserved [.x1, .x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hVH : VM_HI = 0xfc0000 := rfl
  obtain ⟨s1, run1, pc1, ra1, rg1, m1⟩ := bcall (k := 15) (w := 0x55c000ef#32) (off := 1372#21) (tgt := S54_PC_ms_fix_cap)
    (by decide) (by decide) rfl (by decide) s hpc
  have rowv : (s54T nds).row i = 0xfffd30 + 64 * i.log2 := rfl
  have lgi : i.log2 < 9 := by
    have := (Nat.log2_lt (by omega)).mpr (show i < 2 ^ 9 by omega); omega
  have x9 : s1.getReg .x9 = BitVec.ofNat 64 ((s54T nds).row i) := (rg1 _ (by decide)).trans hA.1.2
  obtain ⟨s2, k2, hk2, run2, pc2, x5, rg2, m2⟩ := s54_ms_fix_cap_safe s1 pc1 i (by omega) ((rg1 _ (by decide)).trans hA.1.1)
    ((rg1 _ (by decide)).trans hE.s7) (fun _ => by rw [x9, ad8, rowv]; exact ok_hi (by omega) (by omega) (by omega))
  rw [ra1] at pc2
  obtain ⟨s3, ⟨run3, pc3, rg3, m3⟩⟩ := lz_branchC s2 pc2
  have w2 : s1.getMem (s1.getReg .x9 + 16#64) = s54W i.log2 2 := by
    rw [x9, show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl, ad8, m1, rowW54 hE (by omega) (by omega) (by omega)]
  rw [w2] at x5
  have e : (if ¬ (s2.getReg .x25).toNat < (s2.getReg .x5).toNat then 79 else 17) = (if (s54T nds).cap i ≤ n then 79 else 17) := by
    rw [x5, lz_capv nds h2 hi, rg2 _ (by decide), rg1 _ (by decide), hA.2.2, bv_ofNat_toNat_of_lt hn]
    by_cases c : (s54T nds).cap i ≤ n
    · rw [if_pos (by omega), if_pos c]
    · rw [if_neg (by omega), if_neg c]
  rw [e] at pc3
  have rg : RegsPreserved [.x1, .x5] s s3 := (rg1.trans rg2 (by decide) (by decide)).trans rg3 (fun _ h => h) (by decide)
  have mm : ∀ a, s3.getMem a = s.getMem a := fun a => (m3 a).trans ((m2 a).trans (m1 a))
  exact ⟨s3, 1 + k2 + 1, by omega, (run1.trans run2).trans run3, pc3, hE.keepC rg (by decide) mm,
    ⟨⟨(rg _ (by decide)).trans hA.1.1, (rg _ (by decide)).trans hA.1.2⟩, (rg _ (by decide)).trans hA.2.1, (rg _ (by decide)).trans hA.2.2⟩,
    rg, mm⟩

/-- `bgeu s9, s5` at a nonce node (ms 30). -/
theorem lz_tipB {nds : List (List Node)} {s : MachineState} (hpc : s.pc = ad MB 30) (hE : SEnv nds s) {i n : Nat}
    (hA : AtS (s54T nds) s i n) (hn : n < 2 ^ 64) :
    ∃ t, LzBlk 1 (if 5 ≤ n then 79 else 31) [] s t := by
  obtain ⟨t, h⟩ := lz_branchT s hpc
  have e : (if ¬ (s.getReg .x25).toNat < (s.getReg .x21).toNat then 79 else 31) = (if 5 ≤ n then 79 else 31) := by
    rw [hA.2.2, hE.s5, bv_ofNat_toNat_of_lt hn]
    by_cases c : 5 ≤ n
    · rw [if_pos (by simp; omega), if_pos c]
    · rw [if_neg (by simp; omega), if_neg c]
  exact ⟨t, e ▸ h⟩

/-- `m1_look` (ms 17–18). -/
theorem lz_lookB {nds : List (List Node)} {s : MachineState} (hpc : s.pc = ad MB 17) {i h : Nat}
    (hi : i < 412) (r24 : s.getReg .x24 = BitVec.ofNat 64 (Tab.sa i))
    (hh : s.getMem (BitVec.ofNat 64 (Tab.sa i + 24)) = BitVec.ofNat 64 h) (h64 : h < 2 ^ 64) :
    ∃ t, LzBlk 2 (if h = 0 then 19 else 25) [.x7] s t := by
  have hs : Tab.sa i = 0x110000 + 32 * i := rfl
  obtain ⟨t, H⟩ := lz_look s hpc (by rw [r24, ad8]; exact ok_lo (by rw [hs]; omega) (by rw [hs]; have : VM_LO = 0xf80000 := rfl; omega))
  have e : (if s.getMem (s.getReg .x24 + 24#64) = 0#64 then 19 else 25) = (if h = 0 then 19 else 25) := by
    rw [r24, ad8, hh]
    by_cases c : h = 0
    · subst c; rfl
    · rw [if_neg (fun e => c (by have := congrArg BitVec.toNat e; rwa [bv_ofNat_toNat_of_lt h64] at this)), if_neg c]
  exact ⟨t, e ▸ H⟩

theorem lz_and1 (st : Nat) (h : st < 2 ^ 64) : BitVec.ofNat 64 st &&& 1#64 = BitVec.ofNat 64 (st % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt h, show (1#64 : Word).toNat = 1 from rfl, Nat.and_one_is_mod,
    bv_ofNat_toNat_of_lt (by omega)]

/-- `m1_down` (ms 19–24): to the child that half-step `st` reads. -/
theorem lz_downB {nds : List (List Node)} {s : MachineState} (hpc : s.pc = ad MB 19) {i st : Nat}
    (h1 : 1 ≤ i) (hi : i < 412) (hA : AtN (s54T nds) s i) (r24 : s.getReg .x24 = BitVec.ofNat 64 (Tab.sa i))
    (hst : s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st) (h64 : st < 2 ^ 64) :
    ∃ t, LzBlk 6 11 [.x5, .x8, .x9] s t ∧ AtN (s54T nds) t (2 * i + st % 2) := by
  have hs : Tab.sa i = 0x110000 + 32 * i := rfl
  obtain ⟨t, H, x8, x9⟩ := lz_down s hpc (by rw [r24, ad8]; exact ok_lo (by rw [hs]; omega) (by rw [hs]; have : VM_LO = 0xf80000 := rfl; omega))
  refine ⟨t, H, ?_, ?_⟩
  · rw [x8, hA.1, r24, ad8, hst, lz_shl1 i (by omega), lz_and1 st h64, ad8]
  · rw [x9, hA.2, show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, ad8]
    congr 1
    show 0xfffd30 + 64 * i.log2 + 64 = 0xfffd30 + 64 * (2 * i + st % 2).log2
    rw [log2_kid54 h1 (Nat.mod_lt _ (by omega))]; ring

set_option maxHeartbeats 4000000 in
/-- `jal ms_htip` at a nonce node (ms 31), back at `m1_put`. -/
theorem lz_tipH {nds : List (List Node)} {c : Ctx} (plain : Signer.Plain c) {s : MachineState} (hpc : s.pc = ad MB 31)
    (hE : SEnv nds s) {i n k x : Nat} (hF : Fits (s54T nds) c (.tip 5) i k x) (hA : AtS (s54T nds) s i n) (hn : n < 5) :
    AmtS s (tipP c k x n) 27 fun t e _ m => m = 1 ∧ t.pc = ad MB 32 ∧ SEnv nds t ∧ AtS (s54T nds) t i n ∧ Z.ERegs t e ∧
      e.li = 0 ∧ e.ri = 0 ∧ LzSame nds (fun _ => False) s t ∧ LzKeep nds s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨f1, f2, -, -, -⟩ := id hF
  change 412 ≤ i at f1
  change i < 2 * 412 at f2
  set lf := TopE.physical 3 i with hlf
  have lf_lt : lf < 412 := by
    rw [hlf]; unfold TopE.physical; change (if i < 512 then 312 + (i - 412) else i - 512) < 412; split <;> omega
  obtain ⟨s1, run1, pc1, ra1, rg1, m1⟩ := bcall (k := 31) (w := 0x5e4000ef#32) (off := 1508#21) (tgt := S54_PC_ms_htip)
    (by decide) (by decide) rfl (by decide) s hpc
  have H := s54_ms_htip_safe s1 pc1 nds i n f1 (by omega) (by omega) ((rg1 _ (by decide)).trans hE.gp)
    ((rg1 _ (by decide)).trans hA.1.1) ((rg1 _ (by decide)).trans hA.2.2) (hE.stg.frame fun a _ _ _ => m1 _)
  dsimp only at H
  have p : ∀ k i a, c.finish k i a = pure (merkleNodeOf a, 0) := plain
  have he : tipP c k x n = hQuery (Scheme.Fold.wireFoldLeaf 3 0 lf n (nds.getD lf [])) >>= fun a => pure (⟨merkleNodeOf a, 0, 0, 0⟩ : PEnt) := by
    simp only [tipP, bind_assoc, pure_bind, p, tip_q54 hF hn, hlf]
  rw [he]
  have H' := AmtS.of_run (k1 := 26) (n := 1) (Q := fun t a _ bl => bl = 1 ∧ t.pc = ad MB 32 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧ t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧ t.getReg .x12 = 0#64 ∧
      TipStaged128 t nds ∧ RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s1 t ∧
      MemEqOutside [(0x70000 + 128 * lf, 0x70000 + 128 * lf + 8), (0x1040, 0x1060)] s1 t) H le_rfl
    (fun t a c ⟨h1, h2, h3, h4, h5, h6, h7, _, _, h10, _⟩ _ => ⟨h10, rfl, by rw [h1, ra1], h2, h3, h4, h5, h6, h7⟩)
  refine (AmtS.steps (k1 := 1) (K := 26) run1 le_rfl (AmtS.bind H' le_rfl ?_)).mono le_rfl fun _ _ _ _ _ h => h
  rintro t a k3 n3 hk3 ⟨hb3, q3, v10, v11, v12, stg3, g3, o3⟩
  refine (AmtS.pure ?_).mono (Nat.zero_le _) fun _ _ _ _ _ h => h
  have R : ∀ r, r ∉ [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x12] → t.getReg r = s.getReg r := fun r hr =>
    (g3 r (lz_nm (l' := [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x12]) (by decide) hr)).trans (rg1 r (lz_nm (l' := [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x12]) (by decide) hr))
  have O : ∀ a : Word, (a.toNat < 0x70000 + 128 * lf ∨ 0x70000 + 128 * lf + 8 ≤ a.toNat) → (a.toNat < 0x1040 ∨ 0x1060 ≤ a.toNat) →
      t.getMem a = s.getMem a := fun a h1 h2 => by
    rw [o3 a (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨h1, h2⟩), m1]
  refine ⟨by omega, q3, ?_, ?_, ⟨v10, v11, merkle_hiBit_zero (inMerkle_merkleNodeOf a), by rw [v12]; rfl, Nat.two_pow_pos 16, Nat.two_pow_pos 16⟩,
    rfl, rfl, ?_, ?_, ?_⟩
  · exact SEnv.stgB hE (fun r hr => R r (by revert hr r; decide))
      (fun a ha h => O _ (by rw [tn ha.le]; omega) (by rw [tn ha.le]; omega)) stg3
  · exact ⟨⟨(R _ (by decide)).trans hA.1.1, (R _ (by decide)).trans hA.1.2⟩, (R _ (by decide)).trans hA.2.1, (R _ (by decide)).trans hA.2.2⟩
  · intro a ha h0 hnz _
    unfold Scr at h0; unfold LzNz at hnz
    have hF' : (s54T nds).F = 0xfffca0 := rfl
    rw [hF'] at h0
    exact O _ (by rw [tn ha.le]; omega) (by rw [tn ha.le]; omega)
  · exact fun r hr => R r fun h => hr ((by decide : ∀ x ∈ [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x12], x ∈ allClob) r h)
  · intro a ha
    have a0 := ha (0x1000, 0x1060) (by simp)
    have a1 := ha (0x70000, 0x84c00) (by simp)
    dsimp only at a0 a1
    exact O a (by omega) (by omega)

end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch



set_option Elab.async false

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolfCandidate.S2769.Top

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Lazy phase: the statements of the induction -/


def lfz : Tr → Nat
  | .tip _ => 6
  | .join _ _ l r => 20 + max (lfz l) (lfz r)

def LzNextPost (nds : List (List Node)) (t : Tr) (i : Nat) (st : PSt) (s u : MachineState) (y : Bool × PSt) (κ m : Nat) : Prop :=
  LzInv nds i s u ∧ Even t y.2 ∧ m + Z.have' st = Z.have' y.2 ∧
  if y.1 = true then κ + 99 ≤ 200 * m ∧ ∃ st0 e, y.2 = Z.push e st0 ∧ st0.es.length = st.es.length ∧ st.es.length < t.cap ∧
    u.pc = ad MB 32 ∧ AtS (s54T nds) u i st.es.length ∧ Z.ERegs u e ∧ Z.EOk e st0 ∧ S54LazyAt (s54T nds) u t i st.es.length st0
  else κ ≤ 200 * m + lfz t ∧ u.pc = ad MB 79 ∧ y.2.es.length = st.es.length ∧ S54LazyAt (s54T nds) u t i st.es.length y.2

def LzNextOK (nds : List (List Node)) (c : Ctx) (t : Tr) (i k x : Nat) : Prop :=
  ∀ (s : MachineState) (st : PSt), s.pc = ad MB 11 → SEnv nds s → AtN (s54T nds) s i → S54LazyAt (s54T nds) s t i st.es.length st →
    Even t st → AmtS s (nextP c t k x st) (200 * (Z.most t - Z.have' st) + lfz t) (LzNextPost nds t i st s)

def LzAtJ (nds : List (List Node)) (s : MachineState) (i n : Nat) : Prop := ∃ n', AtS (s54T nds) s i n' ∧ (i ≠ 1 → n' = n)

structure LzHalf (nds : List (List Node)) (β n : Nat) (tl tr : Tr) (i rd : Nat) (es : List PEnt) (h : HalfP) (s : MachineState) : Prop where
  lazy : S54LazyAt (s54T nds) s (.join β n tl tr) i rd (.join es h.l h.r h.s h.q)
  ll : h.l.es.length = (h.s + 1) / 2
  lr : h.r.es.length = h.s / 2
  el : Even tl h.l
  er : Even tr h.r

def LzFillPost (nds : List (List Node)) (β n : Nat) (tl tr : Tr) (i rd : Nat) (es : List PEnt) (h : HalfP) (s u : MachineState)
    (y : Bool × HalfP) (κ m : Nat) : Prop :=
  LzInv nds i s u ∧ LzHalf nds β n tl tr i rd es y.2 u ∧ m + Z.have' h.l + Z.have' h.r = Z.have' y.2.l + Z.have' y.2.r ∧
  if y.1 = true then κ ≤ 200 * m + 2 ∧ u.pc = ad MB 25 ∧ y.2.q ≠ [] ∧ LzAtJ nds u i es.length
  else κ ≤ 200 * m + 8 + max (lfz tl) (lfz tr) ∧ u.pc = ad MB 79 ∧ y.2.q = []

def LzFillOK (nds : List (List Node)) (c : Ctx) (β n : Nat) (tl tr : Tr) (i k x rd : Nat) (es : List PEnt) (fuel : Nat) (h : HalfP) : Prop :=
  ∀ s : MachineState, s.pc = ad MB 17 → SEnv nds s → LzAtJ nds s i es.length → LzHalf nds β n tl tr i rd es h s →
    AmtS s (fillP β (nextP c tl (k - 1) (2 * x)) (nextP c tr (k - 1) (2 * x + 1)) fuel h)
      (200 * (Z.most tl + Z.most tr - (Z.have' h.l + Z.have' h.r)) + 8 + max (lfz tl) (lfz tr)) (LzFillPost nds β n tl tr i rd es h s)

theorem LzSame.mono' {nds : List (List Node)} {A B : Nat → Prop} {s t : MachineState} (h : LzSame nds A s t) (hA : ∀ a, A a → B a) :
    LzSame nds B s t := h.mono hA

end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch



set_option Elab.async false

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolfCandidate.S2769.Top

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Lazy phase: one turn of `fillP` -/

set_option maxHeartbeats 16000000 in
theorem lz_fill_step {nds : List (List Node)} {c : Ctx} {β n : Nat} {tl tr : Tr} {i k x rd : Nat} {es : List PEnt}
    (hF : Fits (s54T nds) c (.join β n tl tr) i k x)
    (hL : LzNextOK nds c tl (2 * i) (k - 1) (2 * x)) (hR : LzNextOK nds c tr (2 * i + 1) (k - 1) (2 * x + 1)) (fuel : Nat) (h : HalfP)
    (hIH : ∀ h' : HalfP, h'.s = h.s + 1 → LzFillOK nds c β n tl tr i k x rd es fuel h') :
    LzFillOK nds c β n tl tr i k x rd es (fuel + 1) h := by
  intro s hpc hE ⟨n', hA, hn'⟩ H
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hs : ∀ j, Tab.sa j = 0x110000 + 32 * j := fun _ => rfl
  obtain ⟨z1, z2, ⟨e0', ps, w0, w1, w2, w3⟩, z4, z5, z6, z7⟩ := H.lazy
  obtain ⟨i1, i2, _, f4, _, fl, fr⟩ := hF
  change i < 412 at i2
  have hll := H.ll
  have hlr := H.lr
  have ml := Z.Even.mostZ H.el
  have mr := Z.Even.mostZ H.er
  have zl : S54LazyAt (s54T nds) s tl (2 * i) h.l.es.length h.l := by
    rwa [show min ((h.s + 1) / 2) h.l.es.length = h.l.es.length by omega] at z6
  have zr : S54LazyAt (s54T nds) s tr (2 * i + 1) h.r.es.length h.r := by
    rwa [show min (h.s / 2) h.r.es.length = h.r.es.length by omega] at z7
  have nl : (s54T nds).Nd (2 * i) := ⟨by omega, by change _ < 2 * 412; omega⟩
  have nr : (s54T nds).Nd (2 * i + 1) := ⟨by omega, by change _ < 2 * 412; omega⟩
  have rl := (zl.nodeZ (by omega)).room
  have rr := (zr.nodeZ (by omega)).room
  have cl := (s54_room_le nds nl).1
  have cr := (s54_room_le nds nr).1
  set B := 200 * (Z.most tl + Z.most tr - (Z.have' h.l + Z.have' h.r)) with hB
  have hh : hd1 ps < 2 ^ 64 := by
    cases ps with
    | nil => decide
    | cons j ps =>
      have := z5 _ (by rw [w0]; exact List.mem_cons_self)
      simp only [hd1]
      split_ifs at this <;> dsimp only at this <;> omega
  obtain ⟨t1, ⟨a1, p1, K1, M1⟩⟩ := lz_lookB (nds := nds) hpc i2 hA.2.1 w2 hh
  have E1 := hE.keepC K1 (by decide) M1
  have A1 : AtS (s54T nds) t1 i n' :=
    ⟨⟨(K1 _ (by decide)).trans hA.1.1, (K1 _ (by decide)).trans hA.1.2⟩, (K1 _ (by decide)).trans hA.2.1, (K1 _ (by decide)).trans hA.2.2⟩
  have hFF : Fits (s54T nds) c (.join β n tl tr) i k x := ⟨i1, i2, by assumption, f4, by assumption, fl, fr⟩
  cases ps with
  | cons j ps =>
    have hq : h.q ≠ [] := by rw [w0]; simp
    rw [fillP, if_pos (by simpa using hq)]
    refine (AmtS.steps (k1 := 2) (K := 0) a1 le_rfl (AmtS.pure ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
    refine ⟨⟨E1, LzKeep.of_eq (rpA K1) M1, LzSame.of_eq M1⟩, ⟨S54LazyAt.frameZ hFF i1 (fun _ _ _ _ _ => M1 _) H.lazy, hll, hlr, H.el, H.er⟩,
      by dsimp only; omega, ?_⟩
    simp only [if_true]
    exact ⟨by omega, by rw [p1, if_neg (by simp [hd1])], hq, n', A1, hn'⟩
  | nil =>
    have hq : h.q = [] := w0
    have hs64 : h.s < 2 ^ 64 := by omega
    obtain ⟨t2, ⟨a2, p2, K2', M2'⟩, A2⟩ := lz_downB (by rw [p1]; rfl) i1 i2 A1.1 A1.2.1 ((M1 _).trans z2) hs64
    have M2 : ∀ a, t2.getMem a = s.getMem a := fun a => (M2' a).trans (M1 a)
    have E2 : SEnv nds t2 := E1.keepC K2' (by decide) M2'
    have K2 : LzKeep nds s t2 := (LzKeep.of_eq (rpA K1) M1).trans (LzKeep.of_eq (rpA K2') M2')
    rw [fillP, if_neg (by simp [hq])]
    rcases Nat.mod_two_eq_zero_or_one h.s with hs0 | hs0
    · -- left child
      have e0 : h.s % 2 = 0 := hs0
      have e1 : (h.s + 1) % 2 = 1 := by omega
      rw [e0, Nat.add_zero] at A2
      simp only [e0, if_true]
      have F2 : S54LazyAt (s54T nds) t2 tl (2 * i) h.l.es.length h.l := S54LazyAt.frameZ fl (by omega) (fun j _ _ a _ => M2 _) zl
      have G := hL t2 h.l p2 E2 A2 F2 H.el
      refine (AmtS.steps (k1 := 8) (K := B + max (lfz tl) (lfz tr)) (a1.trans a2) (by omega)
        (AmtS.bind G (by simp only [hB]; omega) ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
      rintro u ⟨ok, l'⟩ κ m hκ ⟨I, v1, v2, v3⟩
      dsimp only at v1 v2 v3 ⊢
      have nS : ∀ j, ¬ Sub (2 * i) j → 1 ≤ j → j < 824 → ∀ a, S54Own (s54T nds) j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) :=
        fun j h1 h2 h3 a ho => (I.same.own h3 ho (S54SubO.not (by omega) h2 h3 ho h1)).trans (M2 _)
      have nI := nS i (fun h => by have := h.geZ; omega) i1 (by omega)
      have nO : ∀ j, Sub (2 * i + 1) j → j < 824 → ∀ a, S54Own (s54T nds) j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) :=
        fun j hj => nS j (fun h => Sub.neZ i1 h hj) ((by omega : 1 ≤ 2 * i + 1).trans hj.geZ)
      have Yu : S54LazyAt (s54T nds) u tr (2 * i + 1) h.r.es.length h.r := S54LazyAt.frameZ fr (by omega) nO zr
      have Iu : LzInv nds i s u := ⟨I.env, K2.trans I.keep,
        (LzSame.of_eq M2).trans (I.same.mono fun a ⟨j, h1, h2⟩ => ⟨j, Sub.upZ (e := 0) (by omega) h1, h2⟩)⟩
      cases ok with
      | false =>
        simp only [Bool.false_eq_true, if_false] at v3 ⊢
        obtain ⟨v3, v4, v5, v6⟩ := v3
        refine AmtS.pure ⟨Iu, ⟨⟨fun h1 => (z1 h1).frameZ ⟨by omega, by change i < 2 * 412; omega⟩ nI, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans z2, ?_,
          fun y hy => ?_, fun y hy => ?_, by rw [show min ((h.s + 1) / 2) l'.es.length = h.l.es.length by omega]; exact v6,
          by rw [show min (h.s / 2) h.r.es.length = h.r.es.length by omega]; exact Yu⟩, v5.trans H.ll, H.lr, v1, H.er⟩,
          by dsimp only; omega, ?_⟩
        · rw [hq]
          exact ⟨e0', [], rfl, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans w1, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans w2, trivial⟩
        · have := z4 y hy; dsimp only; rw [v5]; exact this
        · rw [hq] at hy; exact absurd hy List.not_mem_nil
        · simp only [Bool.false_eq_true, if_false]
          exact ⟨by omega, v4, hq⟩
      | true =>
        simp only [if_true] at v3 ⊢
        obtain ⟨v3, st0, e, rfl, v5, v6, v7, v8, v9, v10, v11⟩ := v3
        rw [← v5] at v8 v11 v6
        obtain ⟨n2, hn2, hn2'⟩ : ∃ n2, u.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n2 ∧ (i ≠ 1 → n2 = es.length) := by
          by_cases h1 : i = 1
          · exact ⟨(u.getMem (BitVec.ofNat 64 (Tab.sa i))).toNat, by simp, fun h => absurd h1 h⟩
          · exact ⟨es.length, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans (z1 h1).cnt, fun _ => rfl⟩
        have e0' : 2 * i + h.s % 2 = 2 * i := by omega
        have e1' : 2 * i + (h.s + 1) % 2 = 2 * i + 1 := by omega
        have cap := s54_cap_room fl (by omega)
        obtain ⟨v, m', k', b1, a3, p3, E3, A3, N3, W3, Q3, S3, K3⟩ := lz_putS (st := h.s) (n := n2) (e := e) (es := st0.es) (ds := h.r.es)
          v7 I.env i1 i2 (by rw [e0']; exact v8) v9 (by rw [e0']; omega) (by omega) (by omega)
          (by rw [e0']; exact v11.nodeZ (by omega)) (by rw [e1']; exact Yu.nodeZ (by omega)) hn2
          ((nI _ (Or.inl ⟨by omega, by omega⟩)).trans z2) (by omega)
        rw [e0'] at N3 S3
        rw [if_pos e0, f4] at Q3
        have sP : ∀ j, j ≠ i → j ≠ 2 * i → 1 ≤ j → j < 824 → ∀ a, S54Own (s54T nds) j a → v.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a) :=
          fun j h1 h2 h3 h4 a ho => S3.own h4 ho (by
            rintro (⟨h5, _⟩ | h5)
            · exact h2 (s54T_sep nds j (2 * i) a h3 h4 (by omega) (by omega) ho h5)
            · exact h1 (s54T_sep nds j i a h3 h4 i1 (by omega) ho (Or.inl ⟨by omega, by omega⟩)))
        have Lv : S54LazyAt (s54T nds) v tl (2 * i) (st0.es.length + 1) (Z.push e st0) := s54_lazy_push fl (by omega) v11 v10 v6 N3
          (fun a h1 h2 => S3.own (j := 2 * i) (by omega) (Or.inl ⟨by omega, h2⟩) (by
              rintro (⟨_, h5⟩ | h5)
              · exact h5 ⟨h1, h2⟩
              · rw [hs] at h1 h2 h5; omega))
          (fun j h1 h2 h3 => sP j (by have := h1.geZ; omega) h2 ((by omega : 1 ≤ 2 * i).trans h1.geZ) h3)
        have Yv : S54LazyAt (s54T nds) v tr (2 * i + 1) h.r.es.length h.r := S54LazyAt.frameZ fr (by omega) (fun j h1 h2 => sP j
          (by have := h1.geZ; omega) (fun h3 => by subst h3; exact absurd h1.geZ (by omega)) ((by omega : 1 ≤ 2 * i + 1).trans h1.geZ) h2) Yu
        have Nv : i ≠ 1 → S54NodeL (s54T nds) v i rd es := fun h1 => S54NodeL.frameW ⟨by omega, by change i < 2 * 412; omega⟩
          (fun a ho hs' => (S3.own (by omega) ho (by
            rintro (⟨h5, _⟩ | h5)
            · have := s54T_sep nds i (2 * i) a i1 (by omega) (by omega) (by omega) ho h5; omega
            · exact hs' h5)).trans (nI a ho)) (z1 h1)
        have lp : (Z.push e st0).es.length = st0.es.length + 1 := by rw [Z.push_es, List.length_append]; rfl
        have hp := Z.push_have e st0
        have mst := Z.Even.mostZ v1
        have Iv : LzInv nds i s v := ⟨E3, Iu.keep.trans K3, Iu.same.trans (S3.mono (by
          rintro a (⟨h5, _⟩ | h5)
          · exact ⟨2 * i, Sub.upZ (e := 0) (by omega) (Sub.reflZ _), by change _ < 2 * 412; omega, h5⟩
          · exact ⟨i, Sub.reflZ _, by change _ < 2 * 412; omega, Or.inl ⟨by omega, by omega⟩⟩))⟩
        have J := hIH ⟨Z.push e st0, h.r, h.s + 1, newP β (Z.push e st0).es h.r.es h.s⟩ rfl v p3 E3 ⟨n2, A3, hn2'⟩
          ⟨⟨Nv, W3, by rw [Z.push_es]; exact Q3, fun y hy => by have := z4 y hy; dsimp only; rw [lp]; omega,
            fun y hy => (mem_newP hy).2, by rw [show min ((h.s + 1 + 1) / 2) (Z.push e st0).es.length = st0.es.length + 1 by omega]; exact Lv,
            by rw [show min ((h.s + 1) / 2) h.r.es.length = h.r.es.length by omega]; exact Yv⟩, by dsimp only; omega, by dsimp only; omega, v1, H.er⟩
        refine (AmtS.steps a3 b1 (J.mono le_rfl ?_)).mono (by dsimp only [B] at v3 ⊢; omega) (fun _ _ _ _ _ h => h)
        rintro w ⟨ok, h'⟩ κ' m2 _ ⟨j1, j2, j3, j4⟩
        dsimp only at j2 j3 j4
        refine ⟨⟨j1.env, Iv.keep.trans j1.keep, Iv.same.trans j1.same⟩, j2, by dsimp only; omega, ?_⟩
        cases ok
        · simp only [Bool.false_eq_true, if_false] at j4 ⊢
          exact ⟨by omega, j4.2⟩
        · simp only [if_true] at j4 ⊢
          exact ⟨by omega, j4.2⟩
    · -- right child
      have e0 : h.s % 2 = 1 := hs0
      have e1 : (h.s + 1) % 2 = 0 := by omega
      rw [e0] at A2
      simp only [e0, one_ne_zero, if_false]
      have F2 : S54LazyAt (s54T nds) t2 tr (2 * i + 1) h.r.es.length h.r := S54LazyAt.frameZ fr (by omega) (fun j _ _ a _ => M2 _) zr
      have G := hR t2 h.r p2 E2 A2 F2 H.er
      refine (AmtS.steps (k1 := 8) (K := B + max (lfz tl) (lfz tr)) (a1.trans a2) (by omega)
        (AmtS.bind G (by simp only [hB]; omega) ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
      rintro u ⟨ok, l'⟩ κ m hκ ⟨I, v1, v2, v3⟩
      dsimp only at v1 v2 v3 ⊢
      have nS : ∀ j, ¬ Sub (2 * i + 1) j → 1 ≤ j → j < 824 → ∀ a, S54Own (s54T nds) j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) :=
        fun j h1 h2 h3 a ho => (I.same.own h3 ho (S54SubO.not (by omega) h2 h3 ho h1)).trans (M2 _)
      have nI := nS i (fun h => by have := h.geZ; omega) i1 (by omega)
      have nO : ∀ j, Sub (2 * i) j → j < 824 → ∀ a, S54Own (s54T nds) j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) :=
        fun j hj => nS j (fun h => Sub.neZ i1 hj h) ((by omega : 1 ≤ 2 * i).trans hj.geZ)
      have Yu : S54LazyAt (s54T nds) u tl (2 * i) h.l.es.length h.l := S54LazyAt.frameZ fl (by omega) nO zl
      have Iu : LzInv nds i s u := ⟨I.env, K2.trans I.keep,
        (LzSame.of_eq M2).trans (I.same.mono fun a ⟨j, h1, h2⟩ => ⟨j, Sub.upZ (e := 1) (by omega) h1, h2⟩)⟩
      cases ok with
      | false =>
        simp only [Bool.false_eq_true, if_false] at v3 ⊢
        obtain ⟨v3, v4, v5, v6⟩ := v3
        refine AmtS.pure ⟨Iu, ⟨⟨fun h1 => (z1 h1).frameZ ⟨by omega, by change i < 2 * 412; omega⟩ nI, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans z2, ?_,
          fun y hy => ?_, fun y hy => ?_, by rw [show min ((h.s + 1) / 2) h.l.es.length = h.l.es.length by omega]; exact Yu,
          by rw [show min (h.s / 2) l'.es.length = h.r.es.length by omega]; exact v6⟩, H.ll, v5.trans H.lr, H.el, v1⟩,
          by dsimp only; omega, ?_⟩
        · rw [hq]
          exact ⟨e0', [], rfl, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans w1, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans w2, trivial⟩
        · have := z4 y hy; dsimp only; rw [v5]; exact this
        · rw [hq] at hy; exact absurd hy List.not_mem_nil
        · simp only [Bool.false_eq_true, if_false]
          exact ⟨by omega, v4, hq⟩
      | true =>
        simp only [if_true] at v3 ⊢
        obtain ⟨v3, st0, e, rfl, v5, v6, v7, v8, v9, v10, v11⟩ := v3
        rw [← v5] at v8 v11 v6
        obtain ⟨n2, hn2, hn2'⟩ : ∃ n2, u.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n2 ∧ (i ≠ 1 → n2 = es.length) := by
          by_cases h1 : i = 1
          · exact ⟨(u.getMem (BitVec.ofNat 64 (Tab.sa i))).toNat, by simp, fun h => absurd h1 h⟩
          · exact ⟨es.length, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans (z1 h1).cnt, fun _ => rfl⟩
        have e0' : 2 * i + h.s % 2 = 2 * i + 1 := by omega
        have e1' : 2 * i + (h.s + 1) % 2 = 2 * i := by omega
        have cap := s54_cap_room fr (by omega)
        obtain ⟨v, m', k', b1, a3, p3, E3, A3, N3, W3, Q3, S3, K3⟩ := lz_putS (st := h.s) (n := n2) (e := e) (es := st0.es) (ds := h.l.es)
          v7 I.env i1 i2 (by rw [e0']; exact v8) v9 (by rw [e0']; omega) (by omega) (by omega)
          (by rw [e0']; exact v11.nodeZ (by omega)) (by rw [e1']; exact Yu.nodeZ (by omega)) hn2
          ((nI _ (Or.inl ⟨by omega, by omega⟩)).trans z2) (by omega)
        rw [e0'] at N3 S3
        rw [if_neg (by omega), f4] at Q3
        have sP : ∀ j, j ≠ i → j ≠ 2 * i + 1 → 1 ≤ j → j < 824 → ∀ a, S54Own (s54T nds) j a → v.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a) :=
          fun j h1 h2 h3 h4 a ho => S3.own h4 ho (by
            rintro (⟨h5, _⟩ | h5)
            · exact h2 (s54T_sep nds j (2 * i + 1) a h3 h4 (by omega) (by omega) ho h5)
            · exact h1 (s54T_sep nds j i a h3 h4 i1 (by omega) ho (Or.inl ⟨by omega, by omega⟩)))
        have Lv : S54LazyAt (s54T nds) v tr (2 * i + 1) (st0.es.length + 1) (Z.push e st0) := s54_lazy_push fr (by omega) v11 v10 v6 N3
          (fun a h1 h2 => S3.own (j := 2 * i + 1) (by omega) (Or.inl ⟨by omega, h2⟩) (by
              rintro (⟨_, h5⟩ | h5)
              · exact h5 ⟨h1, h2⟩
              · rw [hs] at h1 h2 h5; omega))
          (fun j h1 h2 h3 => sP j (by have := h1.geZ; omega) h2 ((by omega : 1 ≤ 2 * i + 1).trans h1.geZ) h3)
        have Yv : S54LazyAt (s54T nds) v tl (2 * i) h.l.es.length h.l := S54LazyAt.frameZ fl (by omega) (fun j h1 h2 => sP j
          (by have := h1.geZ; omega) (fun h3 => by subst h3; exact Sub.neZ i1 h1 (Sub.reflZ _)) ((by omega : 1 ≤ 2 * i).trans h1.geZ) h2) Yu
        have Nv : i ≠ 1 → S54NodeL (s54T nds) v i rd es := fun h1 => S54NodeL.frameW ⟨by omega, by change i < 2 * 412; omega⟩
          (fun a ho hs' => (S3.own (by omega) ho (by
            rintro (⟨h5, _⟩ | h5)
            · have := s54T_sep nds i (2 * i + 1) a i1 (by omega) (by omega) (by omega) ho h5; omega
            · exact hs' h5)).trans (nI a ho)) (z1 h1)
        have lp : (Z.push e st0).es.length = st0.es.length + 1 := by rw [Z.push_es, List.length_append]; rfl
        have hp := Z.push_have e st0
        have mst := Z.Even.mostZ v1
        have Iv : LzInv nds i s v := ⟨E3, Iu.keep.trans K3, Iu.same.trans (S3.mono (by
          rintro a (⟨h5, _⟩ | h5)
          · exact ⟨2 * i + 1, Sub.upZ (e := 1) (by omega) (Sub.reflZ _), by change _ < 2 * 412; omega, h5⟩
          · exact ⟨i, Sub.reflZ _, by change _ < 2 * 412; omega, Or.inl ⟨by omega, by omega⟩⟩))⟩
        have J := hIH ⟨h.l, Z.push e st0, h.s + 1, newP β h.l.es (Z.push e st0).es h.s⟩ rfl v p3 E3 ⟨n2, A3, hn2'⟩
          ⟨⟨Nv, W3, by rw [Z.push_es]; exact Q3, fun y hy => by have := z4 y hy; dsimp only; rw [lp]; omega,
            fun y hy => (mem_newP hy).2, by rw [show min ((h.s + 1 + 1) / 2) h.l.es.length = h.l.es.length by omega]; exact Yv,
            by rw [show min ((h.s + 1) / 2) (Z.push e st0).es.length = st0.es.length + 1 by omega]; exact Lv⟩, by dsimp only; omega, by dsimp only; omega, H.el, v1⟩
        refine (AmtS.steps a3 b1 (J.mono le_rfl ?_)).mono (by dsimp only [B] at v3 ⊢; omega) (fun _ _ _ _ _ h => h)
        rintro w ⟨ok, h'⟩ κ' m2 _ ⟨j1, j2, j3, j4⟩
        dsimp only at j2 j3 j4
        refine ⟨⟨j1.env, Iv.keep.trans j1.keep, Iv.same.trans j1.same⟩, j2, by dsimp only; omega, ?_⟩
        cases ok
        · simp only [Bool.false_eq_true, if_false] at j4 ⊢
          exact ⟨by omega, j4.2⟩
        · simp only [if_true] at j4 ⊢
          exact ⟨by omega, j4.2⟩

end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch



set_option Elab.async false

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolfCandidate.S2769.Top

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Lazy phase: the loop, a nonce node, a join, and the induction -/

theorem lz_fill_ok {nds : List (List Node)} {c : Ctx} {β n : Nat} {tl tr : Tr} {i k x rd : Nat} {es : List PEnt}
    (hF : Fits (s54T nds) c (.join β n tl tr) i k x)
    (hL : LzNextOK nds c tl (2 * i) (k - 1) (2 * x)) (hR : LzNextOK nds c tr (2 * i + 1) (k - 1) (2 * x + 1)) :
    ∀ (fuel : Nat) (h : HalfP), tl.cap + tr.cap ≤ fuel + h.s → LzFillOK nds c β n tl tr i k x rd es fuel h
  | 0, h, hs => by
      intro s hpc hE hA H
      have hcap : tl.cap = tr.cap := hF.2.2.2.2.1
      have h1 := Z.Even.capZ H.el
      have h2 := Z.Even.capZ H.er
      have h3 := H.ll
      have h4 := H.lr
      have e : fillP β (nextP c tl (k - 1) (2 * x)) (nextP c tr (k - 1) (2 * x + 1)) 0 h =
          fillP β (nextP c tl (k - 1) (2 * x)) (nextP c tr (k - 1) (2 * x + 1)) 1 h := by
        rw [fillP, fillP]
        cases hq : h.q with
        | cons p q => simp
        | nil =>
          rw [if_neg (by simp), if_pos (by omega), Z.next_full H.el (by omega)]
          simp [← hq]
      rw [e]
      refine lz_fill_step hF hL hR 0 h (fun h' hs' s' _ _ _ H' => ?_) s hpc hE hA H
      have h1 := Z.Even.capZ H'.el
      have h2 := Z.Even.capZ H'.er
      have h3 := H'.ll
      have h4 := H'.lr
      omega
  | fuel + 1, h, hs => lz_fill_step hF hL hR fuel h fun h' hs' => lz_fill_ok hF hL hR fuel h' (by omega)

set_option maxHeartbeats 4000000 in
theorem lz_next_tip {nds : List (List Node)} {c : Ctx} (plain : Signer.Plain c) {r i k x : Nat}
    (hF : Fits (s54T nds) c (.tip r) i k x) : LzNextOK nds c (.tip r) i k x := by
  intro s st hpc hE hA hZ hV
  cases st with
  | join => exact hZ.elim
  | tip es =>
  have hF' := hF
  obtain ⟨f1, f2, hr, f4, f5⟩ := hF
  change 412 ≤ i at f1
  change i < 2 * 412 at f2
  have hr5 : r = 5 := hr
  subst hr5
  have hN := hZ.1
  have hl : es.length ≤ 5 := hV
  obtain ⟨t1, a1, p1, E1, A1, K1, M1⟩ := ask_blk hpc hE (by omega) (by omega) hA hN.cnt
  rw [if_pos f1] at p1
  obtain ⟨t2, ⟨a2, p2, K2, M2⟩⟩ := lz_tipB p1 E1 A1 (by omega)
  have M12 : ∀ a, t2.getMem a = s.getMem a := fun a => (M2 a).trans (M1 a)
  have K12 : RegsPreserved [.x5, .x24, .x25] s t2 := K1.trans K2 (fun _ h => h) (by decide)
  have E2 : SEnv nds t2 := E1.keepC K2 (by decide) M2
  have A2 : AtS (s54T nds) t2 i es.length :=
    ⟨⟨(K2 _ (by decide)).trans A1.1.1, (K2 _ (by decide)).trans A1.1.2⟩, (K2 _ (by decide)).trans A1.2.1, (K2 _ (by decide)).trans A1.2.2⟩
  have I2 : LzInv nds i s t2 := ⟨E2, LzKeep.of_eq (rpA K12) M12, LzSame.of_eq M12⟩
  have Z2 : S54LazyAt (s54T nds) t2 (.tip 5) i es.length (.tip es) := S54LazyAt.frameZ hF' (by omega) (fun _ _ _ _ _ => M12 _) hZ
  rw [nextP]
  by_cases hlt : es.length < 5
  · rw [if_pos hlt]
    rw [if_neg (by omega)] at p2
    have H := lz_tipH plain p2 E2 hF' A2 hlt
    refine (AmtS.steps (k1 := 5) (K := 27) (a1.trans a2) (by omega) (AmtS.bind H le_rfl ?_)).mono
      (by simp only [Z.most, Z.have']; omega) (fun _ _ _ _ _ h => h)
    rintro u e κ m hκ ⟨rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine AmtS.pure ⟨⟨h2, I2.keep.trans h8, I2.same.trans (h7.mono fun _ h => h.elim)⟩, by show (es ++ [e]).length ≤ 5; simp; omega,
      by simp [Z.have']; omega, ?_⟩
    simp only [if_true]
    refine ⟨by omega, .tip es, e, rfl, rfl, hlt, h1, h3, h4, ⟨h5, h6⟩, ?_⟩
    exact S54LazyAt.frameZ hF' (by omega) (fun j _ h2 a ho => h7.own h2 ho id) Z2
  · rw [if_neg hlt]
    rw [if_pos (by omega)] at p2
    refine (AmtS.steps (k1 := 5) (K := 0) (a1.trans a2) (by omega) (AmtS.pure ?_)).mono (by simp only [lfz]; omega)
      (fun _ _ _ _ _ h => h)
    refine ⟨I2, hV, by simp, ?_⟩
    simp only [Bool.false_eq_true, if_false]
    exact ⟨by simp only [lfz]; omega, p2, trivial, Z2⟩

set_option maxHeartbeats 8000000 in
theorem lz_next_join {nds : List (List Node)} {c : Ctx} (plain : Signer.Plain c) {β n : Nat} {tl tr : Tr} {i k x : Nat}
    (hF : Fits (s54T nds) c (.join β n tl tr) i k x) (hi : 2 ≤ i)
    (hL : LzNextOK nds c tl (2 * i) (k - 1) (2 * x)) (hR : LzNextOK nds c tr (2 * i + 1) (k - 1) (2 * x + 1)) :
    LzNextOK nds c (.join β n tl tr) i k x := by
  intro s st hpc hE hA hZ hV
  cases st with
  | tip => exact hZ.elim
  | join es l r hs q =>
  have hF' := hF
  obtain ⟨_, f2, f3, _, _, fl, fr⟩ := hF
  change i < 412 at f2
  obtain ⟨f3, f3'⟩ := f3 (by omega)
  obtain ⟨v1, v2, v3, v4, v5⟩ := hV
  have hN := hZ.1 (by omega)
  have ml := Z.Even.mostZ v4
  have mr := Z.Even.mostZ v5
  have hNd : (s54T nds).Nd i := ⟨by omega, by change i < 2 * 412; omega⟩
  have rmi := (s54_room_le nds hNd).1
  have hNr := hN.room
  obtain ⟨t1, a1, p1, E1, A1, K1, M1⟩ := ask_blk hpc hE (by omega) (by omega) hA hN.cnt
  rw [if_neg (by omega)] at p1
  obtain ⟨t2, k2, hk2, a2, p2, E2, A2, K2, M2⟩ := lz_capB p1 E1 hi f2 A1 (by omega)
  have M12 : ∀ a, t2.getMem a = s.getMem a := fun a => (M2 a).trans (M1 a)
  have I2 : LzInv nds i s t2 := ⟨E2, LzKeep.of_eq (rpA (K1.trans K2 (c := [.x1, .x5, .x24, .x25]) (by decide) (by decide))) M12, LzSame.of_eq M12⟩
  have Z2 : S54LazyAt (s54T nds) t2 (.join β n tl tr) i es.length (.join es l r hs q) :=
    S54LazyAt.frameZ hF' (by omega) (fun _ _ _ _ _ => M12 _) hZ
  rw [nextP]
  by_cases hlt : es.length < n
  · rw [if_pos hlt]
    rw [if_neg (by omega)] at p2
    have G := lz_fill_ok hF' hL hR (rd := es.length) (es := es) (tl.cap + tr.cap) ⟨l, r, hs, q⟩ (by omega) t2 p2 E2
      ⟨_, A2, fun _ => rfl⟩ ⟨Z2, v2, v3, v4, v5⟩
    dsimp only at G
    refine (AmtS.steps (k1 := 10) (K := 200 * (Z.most (.join β n tl tr) - Z.have' (.join es l r hs q)) + 8 + max (lfz tl) (lfz tr))
      (a1.trans a2) (by omega) (AmtS.bind G (by simp only [Z.most, Z.have']; omega) ?_)).mono (by simp only [lfz]; omega)
      (fun _ _ _ _ _ h => h)
    rintro u ⟨ok, h⟩ κ m hκ ⟨I, H, u1, u2⟩
    dsimp only at H u1 u2 ⊢
    have Iu : LzInv nds i s u := I2.trans I
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, if_false] at u2 ⊢
      refine AmtS.pure ⟨Iu, ⟨v1, H.ll, H.lr, H.el, H.er⟩, by simp only [Z.have']; omega, ?_⟩
      simp only [Bool.false_eq_true, if_false]
      exact ⟨by simp only [lfz] at u2 ⊢; omega, u2.2.1, rfl, H.lazy⟩
    | true =>
      simp only [if_true] at u2
      obtain ⟨u2, u3, u4, n', u5, u6⟩ := u2
      obtain rfl := u6 (by omega)
      obtain ⟨hl, hr, hs', hq⟩ := h
      cases hq with
      | nil => exact absurd rfl u4
      | cons p q' =>
      dsimp only at H u1 ⊢
      obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := H.lazy
      have n6 := z6.nodeZ (by omega)
      have n7 := z7.nodeZ (by omega)
      have zp := z5 p List.mem_cons_self
      have hl6 := H.ll
      have r6 := n6.room
      have rm6 := (s54_room_le nds (i := 2 * i) ⟨by omega, by change _ < 2 * 412; omega⟩).1
      have P := lz_pair plain u3 I.env hi f2 u5 f3' z2 (by omega) z3 n6.ents n7.ents n6.room n7.room zp.1 zp.2
      have ml' := Z.Even.mostZ H.el
      have mr' := Z.Even.mostZ H.er
      dsimp only at ml' mr'
      refine AmtS.bind P (by simp only [Z.most, Z.have'] at u2 ⊢; omega) ?_
      rintro w e κ' m' hκ' ⟨rfl, w1, w2, w3, w4, w5, w6, w7, w8, w9⟩
      have oth : ∀ j, j ≠ i → 1 ≤ j → j < 824 → ∀ a, S54Own (s54T nds) j a → w.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a) :=
        fun j h1 h2 h3 a ho => w8.own h3 ho fun h4 => h1 (s54T_sep nds j i a h2 h3 (by omega) (by omega) ho (Or.inl ⟨by omega, by omega⟩))
      refine AmtS.pure ⟨⟨w2, Iu.keep.trans w9, Iu.same.trans (w8.mono fun a h => ⟨i, Sub.reflZ _, by change _ < 2 * 412; omega, Or.inl ⟨by omega, by omega⟩⟩)⟩,
        ⟨by simp only [List.length_append, List.length_singleton]; omega, H.ll, H.lr, H.el, H.er⟩,
        by simp only [Z.have', List.length_append, List.length_singleton]; omega, ?_⟩
      simp only [if_true]
      refine ⟨by omega, .join es hl hr hs' q', e, rfl, rfl, hlt, w1, w3, w4, ⟨by rw [w5]; exact zp.1, by rw [w6]; exact zp.2⟩, ?_⟩
      refine ⟨fun h1 => S54NodeL.frameW hNd (fun a ho h2 => w8.own (by omega) ho fun h3 => h2 ⟨by omega, h3.2⟩) (z1 h1),
        ?_, w7, z4, fun y hy => z5 y (List.mem_cons_of_mem _ hy), ?_, ?_⟩
      · exact (w8.own (j := i) (by omega) (Or.inl ⟨by omega, by omega⟩) (by omega)).trans z2
      · exact S54LazyAt.frameZ fl (by omega) (fun j h1 h2 => oth j (by have := h1.geZ; omega) (by have := h1.geZ; omega) h2) z6
      · exact S54LazyAt.frameZ fr (by omega) (fun j h1 h2 => oth j (by have := h1.geZ; omega) (by have := h1.geZ; omega) h2) z7
  · rw [if_neg hlt]
    rw [if_pos (by omega)] at p2
    refine (AmtS.steps (k1 := 10) (K := 0) (a1.trans a2) (by omega) (AmtS.pure ?_)).mono (by simp only [lfz]; omega)
      (fun _ _ _ _ _ h => h)
    refine ⟨I2, ⟨v1, v2, v3, v4, v5⟩, by simp, ?_⟩
    simp only [Bool.false_eq_true, if_false]
    exact ⟨by simp only [lfz]; omega, p2, trivial, Z2⟩

/-- **The lazy phase below the root.** -/
theorem lz_next_spec {nds : List (List Node)} {c : Ctx} (plain : Signer.Plain c) :
    ∀ (t : Tr) (i k x : Nat), Fits (s54T nds) c t i k x → 2 ≤ i → LzNextOK nds c t i k x
  | .tip _, _, _, _, hF, _ => lz_next_tip plain hF
  | .join _ _ tl tr, i, k, x, hF, hi => lz_next_join plain hF hi (lz_next_spec plain tl _ _ _ hF.2.2.2.2.2.1 (by omega))
      (lz_next_spec plain tr _ _ _ hF.2.2.2.2.2.2 (by omega))

end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch



set_option Elab.async false

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolfCandidate.S2769.Top

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Lazy phase from the root: `S54LazyTop'` -/

theorem lz_have_tot : ∀ st : PSt, Z.have' st = tot st
  | .tip _ => rfl
  | .join _ l r _ _ => by simp only [Z.have', tot, lz_have_tot l, lz_have_tot r]
theorem lz_have_init : ∀ t : Tr, Z.have' (PSt.init t) = 0
  | .tip _ => rfl
  | .join _ _ l r => by simp [PSt.init, Z.have', lz_have_init l, lz_have_init r]
theorem lz_init_es (t : Tr) : (PSt.init t).es = [] := by cases t <;> rfl
theorem lz_even_init : ∀ t : Tr, Even t (PSt.init t)
  | .tip _ => Nat.zero_le _
  | .join _ _ l r => ⟨Nat.zero_le _, by rw [lz_init_es]; rfl, by rw [lz_init_es]; rfl, lz_even_init l, lz_even_init r⟩
theorem lz_most_hard : ∀ t : Tr, Z.most t ≤ t.hardAt
  | .tip _ => le_rfl
  | .join _ n l r => by have := lz_most_hard l; have := lz_most_hard r; simp only [Z.most, Tr.hardAt]; omega

theorem lz_fz_le {nds : List (List Node)} {c : Ctx} : ∀ {t : Tr} {i k x : Nat}, Fits (s54T nds) c t i k x → 1 ≤ i →
    lfz t + 20 * i.log2 ≤ 186
  | .tip _, i, _, _, hF, hi => by
      have h1 : i < 824 := hF.2.1
      have : i.log2 < 10 := (Nat.log2_lt (by omega)).mpr (by omega)
      simp only [lfz]; omega
  | .join _ _ l r, i, _, _, hF, hi => by
      have h1 := lz_fz_le hF.2.2.2.2.2.1 (by omega)
      have h2 := lz_fz_le hF.2.2.2.2.2.2 (by omega)
      rw [show 2 * i = 2 * i + 0 from rfl, log2_kid54 hi (by omega)] at h1
      rw [log2_kid54 hi (by omega)] at h2
      simp only [lfz]; omega

theorem lz_chg {nds : List (List Node)} {s u : MachineState} (h : LzSame nds (S54SubO (s54T nds) 1) s u) :
    S54ChgL (s54T nds) (Sub 1) s u := fun a ha h1 h2 h3 =>
  h a ha h1 h2 fun ⟨j, h4, h5, h6⟩ => h3 j h4.geZ h5 h4 h6

set_option maxHeartbeats 8000000 in
/-- **The lazy phase** (ms 11–36), with 200 steps per entry and 200 once. -/
theorem s54_lazy_top : S54LazyTop' 200 200 := by
  intro nds c β n tl tr k s plain hF hE hpc h8 h9 h24 hZ
  have fl := hF.2.2.2.2.2.1
  have fr := hF.2.2.2.2.2.2
  have zl := lz_fz_le fl (by omega)
  have zr := lz_fz_le fr (by omega)
  rw [show (2 * 1 : Nat).log2 = 1 by decide] at zl
  rw [show (2 * 1 + 1 : Nat).log2 = 1 by decide] at zr
  have ml := lz_most_hard tl
  have mr := lz_most_hard tr
  have hA : AtS (s54T nds) s 1 (s.getReg .x25).toNat := ⟨⟨h8, h9⟩, h24, by simp⟩
  have G := lz_fill_ok hF (lz_next_spec plain tl _ _ _ fl (by omega)) (lz_next_spec plain tr _ _ _ fr (by omega)) (rd := 0) (es := [])
    (tl.cap + tr.cap) ⟨PSt.init tl, PSt.init tr, 0, []⟩ (by omega) s hpc hE ⟨_, hA, fun h => absurd rfl h⟩
    ⟨hZ, by simp [lz_init_es], by simp [lz_init_es], lz_even_init tl, lz_even_init tr⟩
  simp only [lz_have_init] at G
  rw [← bind_pure (fillP _ _ _ _ _)]
  refine AmtS.bind G (by omega) ?_
  rintro u ⟨ok, h⟩ κ m hκ ⟨I, H, u1, u2⟩
  dsimp only at H u1 u2
  rw [lz_have_init, lz_have_init, lz_have_tot, lz_have_tot] at u1
  have e1 := Z.Even.mostZ H.el
  have e2 := Z.Even.mostZ H.er
  rw [lz_have_tot] at e1 e2
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, if_false] at u2
    refine AmtS.pure ⟨I.env, I.keep.1, I.keep.2, lz_chg I.same, H.lazy, H.ll, H.lr, H.el, H.er, by omega,
      by omega, ?_⟩
    dsimp only; rw [u2.2.2]; exact u2.2.1
  | true =>
    simp only [if_true] at u2
    obtain ⟨u2, u3, u4, n', u5, _⟩ := u2
    obtain ⟨hl, hr, hs, hq⟩ := h
    cases hq with
    | nil => exact absurd rfl u4
    | cons p q =>
    dsimp only at H u1 e1 e2
    obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := H.lazy
    have zp := z5 p List.mem_cons_self
    have n6 := z6.nodeZ (by omega)
    have n7 := z7.nodeZ (by omega)
    have r6 := n6.room
    have r7 := n7.room
    have q6 := (s54_room_le nds (i := 2 * 1) ⟨by omega, by change _ < 2 * 412; omega⟩).1
    have q7 := (s54_room_le nds (i := 2 * 1 + 1) ⟨by omega, by change _ < 2 * 412; omega⟩).1
    have hl6 := H.ll
    obtain ⟨t, k1, hk1, a, p1, x10, x11, K1, M1⟩ := lz_pload u3 I.env le_rfl (by omega) u5 z2 (by omega) z3 (by omega) (by omega)
    rw [if_pos rfl] at p1
    refine (AmtS.steps (k1 := 13) (K := 0) a hk1 (AmtS.pure ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
    have Kt := I.keep.trans (LzKeep.of_eq (rpA K1) M1)
    exact ⟨I.env.keepC K1 (by decide) M1, Kt.1, Kt.2, lz_chg (I.same.trans (LzSame.of_eq M1)),
      S54LazyAt.frameZ hF le_rfl (fun _ _ _ _ _ => M1 _) H.lazy, H.ll, H.lr, H.el, H.er, by omega,
      by omega, p1, (K1 _ (by decide)).trans (u5.1.2.trans rfl), x10, x11⟩

theorem s54_lazy_budget : ∀ β n tl tr, htShape 3 = .join β n tl tr → 200 * (tl.hardAt + tr.hardAt) + 200 ≤ 300000000 := by
  intro β n tl tr h
  have := (s54_budget_B β n tl tr h).2
  omega

end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
end

/-! ## Formerly module `ShrincsGolfCandidate.Match.Machine.S54KgSearchC` -/
section
set_option Elab.async false

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolfCandidate.S2769.Top

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

abbrev mS (k n : Nat) : List (BitVec 32) := (CODE_ms_search.drop k).take n

theorem msub (k n : Nat) (h : k + n ≤ 279 := by decide) : CodeAt s54KgImage (ad MB k) (mS k n) :=
  CodeAt.sub codeAt_ms_search k n (by simpa [CODE_ms_search] using h)

/-- A straight run of the search code: `n` steps, `c` cycles, to word `p`; only `cl` changed. -/
structure Sp (n c p : Nat) (cl : List Reg) (s t : MachineState) : Prop where
  run : SafeSteps s54KgImage s n c t
  pc : t.pc = ad MB p
  regs : RegsPreserved cl s t

theorem Sp.keep {n c p : Nat} {cl : List Reg} {s t : MachineState} (h : Sp n c p cl s t) (r : Reg)
    (hr : r ∉ cl := by decide) : t.getReg r = s.getReg r := h.regs r hr

/-- A safe word address of the S54 machine. -/
abbrev OK (a : Word) : Prop := ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe.safeAccessValid a 8 = true

theorem shN (k : Nat) (h : k < 64 := by decide) : ((BitVec.ofNat 64 k : Word).toNat % 64) = k := by
  rw [BitVec.toNat_ofNat]; omega

/-! ### Pick loop blocks (ms 51–78) -/

shrincs_block kPA := symRun {} (mS 51 3) 0x1000#64 3
shrincs_block kPH := symRun {} (mS 54 1) 0x1000#64 9
shrincs_block kPI := symRun {} (mS 55 2) 0x1000#64 2
shrincs_block kPR := symRun {} (mS 58 11) 0x1000#64 19
shrincs_block kPK := symRun { noAlias := true } (mS 69 6) 0x1000#64 6
shrincs_block kPE := symRun {} (mS 75 3) 0x1000#64 9

theorem pA (s : MachineState) (hpc : s.pc = ad MB 51) :
    ∃ t, Sp 3 3 54 [.x8, .x9, .x27] s t ∧ t.getReg .x9 = s.getReg .x2 + 144#64 ∧
      t.getReg .x8 = 2#64 ∧ t.getReg .x27 = 2#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kPA rfl (msub 51 3) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kPA.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem pH (s : MachineState) (hpc : s.pc = ad MB 54) :
    ∃ t, Sp 1 1 (if s.getReg .x8 = s.getReg .x27 then 55 else 57) [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kPH rfl (msub 54 1) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kPH.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem pI (s : MachineState) (hpc : s.pc = ad MB 55) :
    ∃ t, Sp 2 2 57 [.x9, .x27] s t ∧ t.getReg .x27 = s.getReg .x27 <<< 1 ∧
      t.getReg .x9 = s.getReg .x9 + 64#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kPI rfl (msub 55 2) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kPI.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem pR (s : MachineState) (hpc : s.pc = ad MB 58)
    (h0 : OK (s.getReg .x19 + s.getReg .x8 <<< 5 + 24#64))
    (h1 : OK (s.getReg .x13 + s.getMem (s.getReg .x19 + s.getReg .x8 <<< 5 + 24#64) * s.getReg .x18))
    (h2 : OK (s.getReg .x13 + s.getMem (s.getReg .x19 + s.getReg .x8 <<< 5 + 24#64) * s.getReg .x18 + 8#64))
    (h3 : OK (s.getReg .x19 + s.getReg .x8 <<< 5))
    (h4 : OK (s.getReg .x19 + s.getReg .x8 <<< 5 + 8#64))
    (h5 : OK (s.getReg .x19 + s.getReg .x8 <<< 5 + 16#64)) :
    ∃ t, Sp 11 14 (if (s.getReg .x8).toNat < (s.getReg .x20).toNat then 69 else 75)
        [.x5, .x7, .x14, .x15, .x28, .x31] s t ∧
      t.getReg .x28 = s.getReg .x13 + s.getMem (s.getReg .x19 + s.getReg .x8 <<< 5 + 24#64) * s.getReg .x18 ∧
      ∀ a, t.getMem a = if a = s.getReg .x19 + s.getReg .x8 <<< 5 + 16#64 then 0#64
        else if a = s.getReg .x19 + s.getReg .x8 <<< 5 + 8#64 then
          s.getMem (s.getReg .x13 + s.getMem (s.getReg .x19 + s.getReg .x8 <<< 5 + 24#64) * s.getReg .x18 + 8#64)
        else if a = s.getReg .x19 + s.getReg .x8 <<< 5 then
          s.getMem (s.getReg .x13 + s.getMem (s.getReg .x19 + s.getReg .x8 <<< 5 + 24#64) * s.getReg .x18)
        else s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kPR rfl (msub 58 11) s hpc (by
      simp only [Result.obligsSafe, kPR.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, shN 5]
      exact ⟨h5, h4, h3, h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩, (rfl),
    fun a => by simp only [SymState.toState_getMem, kPR.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, shN 5] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kPR.res, E.eval]; exact pcF (by sr_c) rfl rfl
theorem hu_lt (w : Word) (k : Nat) : ((UnOp.ld LoadKind.hu k).eval w).toNat < 2 ^ 16 := by
  show ((extractHalfword w (k / 2)).zeroExtend 64).toNat < 2 ^ 16
  rw [extractHalfword_zeroExtend_toNat]; exact Nat.mod_lt _ (by decide)

theorem pK (s : MachineState) (hpc : s.pc = ad MB 69)
    (h0 : OK (s.getReg .x19 + s.getReg .x8 <<< 6 + 56#64)) (h1 : OK (s.getReg .x19 + s.getReg .x8 <<< 6 + 24#64))
    (h2 : s.getReg .x28 + 16#64 ≠ s.getReg .x19 + s.getReg .x8 <<< 6 + 24#64)
    (h3 : ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe.safeAccessValid (s.getReg .x28 + 18#64) 2 = true)
    (h4 : (s.getReg .x28).toNat % 8 = 0)
    (h5 : ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe.safeAccessValid (s.getReg .x28 + 16#64) 2 = true) :
    ∃ t, Sp 6 6 75 [.x5, .x6] s t ∧ ∃ v0 v1 : Word, v0.toNat < 2 ^ 16 ∧ v1.toNat < 2 ^ 16 ∧
      ∀ a, t.getMem a = if a = s.getReg .x19 + s.getReg .x8 <<< 6 + 56#64 then v1
        else if a = s.getReg .x19 + s.getReg .x8 <<< 6 + 24#64 then v0 else s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kPK rfl (msub 69 6) s hpc (by
      simp only [Result.obligsSafe, kPK.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, shN 6]
      exact ⟨h0, h2, h3, h1, h4, h5⟩), ?_, SymState.regsPreserved rfl s _⟩,
    _, _, hu_lt (s.getMem (s.getReg .x28 + 16#64)) 0, hu_lt (s.getMem (s.getReg .x28 + 16#64)) 2, fun a => ?_⟩
  · rw [SymState.toState_pc]; dsimp only [kPK.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · simp only [SymState.toState_getMem, kPK.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, shN 6]

theorem pE (s : MachineState) (hpc : s.pc = ad MB 75) :
    ∃ t, Sp 3 3 (if (s.getReg .x8 + 1#64).toNat < (s.getReg .x20 <<< 1).toNat then 54 else 78) [.x5, .x8] s t ∧
      t.getReg .x8 = s.getReg .x8 + 1#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kPE rfl (msub 75 3) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kPE.res, E.eval, BinOp.eval]; exact pcT (by rw [shN 1]; exact cU _ _) rfl rfl

/-- `ms_base` called at word `k`, back at `k + 1`. -/
theorem callBase {k : Nat} (hk : k < 279) {w : BitVec 32} {off : BitVec 21}
    (hw : mS k 1 = [w]) (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (ht : ad MB k + signExtend21 off = S54_PC_ms_base) (s : MachineState) (hpc : s.pc = ad MB k)
    (hok0 : OK (s.getReg .x9)) (hok8 : OK (s.getReg .x9 + 8#64)) :
    ∃ t, SafeSteps s54KgImage s 6 9 t ∧ t.pc = ad MB (k + 1) ∧
      t.getReg .x13 = s.getMem (s.getReg .x9 + 8#64) * s.getReg .x8 + s.getMem (s.getReg .x9) ∧
      RegsPreserved [.x1, .x5, .x6, .x13] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u, h1, p1, _, r1, g1, m1⟩ := s54_call_safe (hw ▸ msub k 1 (by omega)) hd ht s hpc
  obtain ⟨v, h2, p2, e2, g2, m2⟩ := s54_ms_base_safe u p1 (by rw [g1 _ (by decide)]; exact hok0)
    (by rw [g1 _ (by decide)]; exact hok8)
  refine ⟨v, h1.trans h2, by rw [p2, r1]; unfold ad; rw [BitVec.add_assoc, ad8, Nat.mul_succ], ?_, ?_, fun a => (m2 a).trans (m1 a)⟩
  · rw [e2, g1 _ (by decide), g1 _ (by decide), m1, m1]
  · exact g1.trans g2 (by simp) (by simp)


/-! ### Arithmetic -/

abbrev gw (s : MachineState) (a : Nat) : Word := s.getMem (BitVec.ofNat 64 a)

theorem tnat {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := bv_ofNat_toNat_of_lt h

theorem shl_nat (h i k : Nat) (hk : k < 64) : BitVec.ofNat 64 h + BitVec.ofNat 64 i <<< k = BitVec.ofNat 64 (h + 2 ^ k * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod, ← Nat.add_mod, Nat.mul_comm]

theorem add_nat (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := bv_ofNat_add a b

theorem mul24 (e y : Nat) : BitVec.ofNat 64 e + BitVec.ofNat 64 y * 24#64 = BitVec.ofNat 64 (e + 24 * y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [show (24 : Nat) % 2 ^ 64 = 24 from rfl, Nat.mod_mul_mod, ← Nat.add_mod, Nat.mul_comm]

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (BitVec.ofNat 64 a = BitVec.ofNat 64 b) ↔ a = b :=
  ⟨fun h => by have := congrArg BitVec.toNat h; rwa [tnat ha, tnat hb] at this, fun h => by rw [h]⟩

theorem okW {a : Nat} (h8 : a % 8 = 0) (h : a + 8 ≤ VM_LO) : OK (BitVec.ofNat 64 a) := ok_lo h8 h

/-- Words of the table rows. -/
theorem rowT {s : MachineState} {nds : List (List Node)} (ht : S54MsTabAt s 0xfffd30#64) {i k : Nat} (h1 : 1 ≤ i) (hi : i < 824)
    (hk : k < 8) :
    s.getMem (BitVec.ofNat 64 ((s54T nds).row i + 8 * k)) = s54W i.log2 k := by
  have hl : i.log2 < 10 := (Nat.log2_lt (by omega)).mpr (by omega)
  have e := ht (8 * i.log2 + k) (by omega)
  rw [show (0xfffd30#64 : Word) + BitVec.ofNat 64 (8 * (8 * i.log2 + k)) =
      BitVec.ofNat 64 ((s54T nds).row i + 8 * k) by
    rw [show (0xfffd30#64 : Word) = BitVec.ofNat 64 0xfffd30 from rfl, bv_ofNat_add]
    unfold Tab.row; congr 1; simp only [s54T, KG_SP69]; omega] at e
  rw [e]; unfold s54W; congr 1

theorem s54T_w01 (nds : List (List Node)) (d : Nat) (j : Nat) (hj : j ≠ 6) : (s54T nds).w d j = s54W d j := by
  simp only [s54T]; rw [if_neg (by omega)]

/-- The entries of node `i` start at `[row + 8] * i + [row]`. -/
theorem ebT {s : MachineState} {nds : List (List Node)} (ht : S54MsTabAt s 0xfffd30#64) {i : Nat} (hi : (s54T nds).Nd i) :
    s.getMem (BitVec.ofNat 64 ((s54T nds).row i) + 8#64) * BitVec.ofNat 64 i + s.getMem (BitVec.ofNat 64 ((s54T nds).row i)) =
      BitVec.ofNat 64 ((s54T nds).eb i) := by
  obtain ⟨i1, i2⟩ := hi
  have h1 := rowT (nds := nds) ht (i := i) (k := 1) (by omega) (by change i < 2 * 412 at i2; omega) (by decide)
  have h0 := rowT (nds := nds) ht (i := i) (k := 0) (by omega) (by change i < 2 * 412 at i2; omega) (by decide)
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, add_nat, h1]
  rw [show (s54T nds).row i + 8 * 0 = (s54T nds).row i by omega] at h0
  rw [h0, ← s54T_w01 nds _ 1 (by decide), ← s54T_w01 nds _ 0 (by decide)]
  exact (s54_eb_ok nds ⟨i1, i2⟩).1

/-! ### The pick loop -/

abbrev pkCl : List Reg := [.x1, .x5, .x6, .x7, .x8, .x9, .x13, .x14, .x15, .x27, .x28, .x31]

/-- Facts of the start of the pick loop that it keeps reading. -/
structure PK0 (nds : List (List Node)) (x1 x2 : Nat) (e2 e3 : PEnt) (s : MachineState) : Prop where
  s19 : s.getReg .x19 = 0x50000#64
  s20 : s.getReg .x20 = 412#64
  s18 : s.getReg .x18 = 24#64
  tab : S54MsTabAt s 0xfffd30#64
  en2 : EntAt s ((s54T nds).eb 2) x1 e2
  en3 : EntAt s ((s54T nds).eb 3) x2 e3
  b2 : x1 < (s54T nds).room 2
  b3 : x2 < (s54T nds).room 3

/-- The pick loop before node `i`. -/
structure PL (nds : List (List Node)) (x1 x2 : Nat) (e2 e3 : PEnt) (s u : MachineState) (i : Nat) : Prop where
  pc : u.pc = ad MB (if i < 824 then 54 else 78)
  r8 : u.getReg .x8 = BitVec.ofNat 64 i
  lv : ∃ k, 1 ≤ k ∧ u.getReg .x27 = BitVec.ofNat 64 (2 ^ k) ∧ u.getReg .x9 = BitVec.ofNat 64 (KG_SP69 + 64 * (k - 1)) ∧
    2 ^ (k - 1) < i ∧ i ≤ 2 ^ k
  regs : RegsPreserved pkCl s u
  mem : ∀ a, a < 2 ^ 64 → (a < 0x50040 ∨ 0x56700 ≤ a) → gw u a = gw s a
  sl : ∀ m, 4 ≤ m → m < 824 → m / 2 < i → i ≤ m → (gw u (0x50000 + 32 * m + 24)).toNat < 2 ^ 16
  s2 : i ≤ 2 → gw u 0x50058 = BitVec.ofNat 64 x1
  s3 : i ≤ 3 → gw u 0x50078 = BitVec.ofNat 64 x2
  r2 : 2 < i → gw u 0x50040 = nodeLo0 e2.v ∧ gw u 0x50048 = nodeLo1 e2.v
  r3 : 3 < i → gw u 0x50060 = nodeLo0 e3.v ∧ gw u 0x50068 = nodeLo1 e3.v

theorem room_lt (nds : List (List Node)) {i : Nat} (hi : (s54T nds).Nd i) : (s54T nds).room i < 2 ^ 16 := by
  have := (s54_room_le nds hi).1; omega

/-- The row and the level counter at the head of the loop. -/
theorem pk_head {nds : List (List Node)} {x1 x2 : Nat} {e2 e3 : PEnt} {s u : MachineState} {i : Nat}
    (I : PL nds x1 x2 e2 e3 s u i) (i2 : 2 ≤ i) (i3 : i < 824) :
    ∃ v n, n ≤ 3 ∧ Sp n n 57 [.x9, .x27] u v ∧ v.getReg .x9 = BitVec.ofNat 64 ((s54T nds).row i) ∧ (∀ a, v.getMem a = u.getMem a) ∧
      ∃ k, 1 ≤ k ∧ v.getReg .x27 = BitVec.ofNat 64 (2 ^ k) ∧ 2 ^ (k - 1) < i + 1 ∧ i + 1 ≤ 2 ^ k ∧
        (i + 1 ≤ 2 ^ k → v.getReg .x9 = BitVec.ofNat 64 (KG_SP69 + 64 * (k - 1))) := by
  obtain ⟨k, k1, h27, h9, hk1, hk2⟩ := I.lv
  have pc0 : u.pc = ad MB 54 := by rw [I.pc, if_pos i3]
  obtain ⟨u1, H1, m1⟩ := pH u pc0
  have kk : k ≤ 10 := by
    by_contra h
    have : 2 ^ 10 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have p64 : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have row : ∀ l, i.log2 = l → (s54T nds).row i = KG_SP69 + 64 * l := fun l h => by
    unfold Tab.row; rw [h]; rfl
  by_cases hi : i = 2 ^ k
  · rw [if_pos (by rw [I.r8, h27, hi])] at H1
    have H1' : Sp 1 1 55 [] u u1 := ⟨H1.run, H1.pc, H1.regs⟩
    obtain ⟨u2, H2, e27, e9, m2⟩ := pI u1 H1'.pc
    refine ⟨u2, 3, le_rfl, ⟨H1.run.trans H2.run, H2.pc, H1.regs.trans H2.regs (by simp) (by simp)⟩, ?_, fun a => (m2 a).trans (m1 a), k + 1, by omega, ?_, ?_, ?_, ?_⟩
    · rw [e9, H1.regs .x9 (by simp), h9, row k ((Nat.log2_eq_iff (by omega)).2 ⟨by omega, by rw [Nat.pow_succ]; omega⟩)]
      rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, add_nat]; congr 1
      have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
      rcases k with _ | k
      · omega
      · simp only [Nat.add_sub_cancel]; ring
    · rw [e27, H1.regs .x27 (by simp), h27]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, tnat p64, tnat (by rw [Nat.pow_succ]; omega), Nat.shiftLeft_eq, Nat.pow_succ]
      exact Nat.mod_eq_of_lt (by rw [← Nat.pow_succ]; exact Nat.pow_lt_pow_right (by decide) (by omega))
    · simp only [Nat.add_sub_cancel]; omega
    · rw [Nat.pow_succ]; omega
    · intro _
      rw [e9, H1.regs .x9 (by simp), h9, show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, add_nat]; congr 1
      simp only [Nat.add_sub_cancel]
      rcases k with _ | k
      · omega
      · simp only [Nat.add_sub_cancel]; ring
  · rw [if_neg (by rw [I.r8, h27, ofNat_inj (by omega) p64]; exact hi)] at H1
    refine ⟨u1, 1, by decide, ⟨H1.run, H1.pc, fun r _ => H1.regs r (by simp)⟩, ?_, m1, k, k1, (H1.regs .x27 (by simp)).trans h27, by omega, by omega,
      fun _ => (H1.regs .x9 (by simp)).trans h9⟩
    rw [H1.regs .x9 (by simp), h9, row (k - 1) ((Nat.log2_eq_iff (by omega)).2 ⟨by omega, by
        rw [show k - 1 + 1 = k by omega]; omega⟩)]

theorem pk_step {nds : List (List Node)} {x1 x2 : Nat} {e2 e3 : PEnt} {s u : MachineState} {i : Nat}
    (P : PK0 nds x1 x2 e2 e3 s) (I : PL nds x1 x2 e2 e3 s u i) (i2 : 2 ≤ i) (i3 : i < 824) :
    ∃ v n c, n ≤ 30 ∧ SafeSteps s54KgImage u n c v ∧ PL nds x1 x2 e2 e3 s v (i + 1) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have nd : (s54T nds).Nd i := ⟨i2, by change i < 2 * 412; omega⟩
  obtain ⟨eo, e8, elo, ehi⟩ := s54_eb_ok nds nd
  have rl := room_lt nds nd
  have hl : i.log2 < 10 := (Nat.log2_lt (by omega)).mpr (by omega)
  have rowv : (s54T nds).row i = 0xfffd30 + 64 * i.log2 := rfl
  obtain ⟨v1, n1, hn1, H1, r9, m1, k, k1, h27, hk1, hk2, h9'⟩ := pk_head I i2 i3
  have k19 : ∀ {w : MachineState}, RegsPreserved pkCl s w → w.getReg .x19 = 0x50000#64 := fun g => (g _ (by decide)).trans P.s19
  have k20 : ∀ {w : MachineState}, RegsPreserved pkCl s w → w.getReg .x20 = 412#64 := fun g => (g _ (by decide)).trans P.s20
  have k18 : ∀ {w : MachineState}, RegsPreserved pkCl s w → w.getReg .x18 = 24#64 := fun g => (g _ (by decide)).trans P.s18
  have G1 : RegsPreserved pkCl s v1 := I.regs.trans H1.regs (by simp) (by simp)
  have r8 : v1.getReg .x8 = BitVec.ofNat 64 i := (H1.regs .x8 (by simp)).trans I.r8
  -- the entries of node `i`
  obtain ⟨v2, H2, p2, e13, g2, m2⟩ := callBase (k := 57) (w := 0x510000ef#32) (off := 0x510#21) (by decide) (by decide) rfl (by decide) v1 H1.pc
    (by rw [r9]; exact ok_hi (by omega) (by unfold VM_HI; omega) (by omega))
    (by rw [r9, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, add_nat]; exact ok_hi (by omega) (by unfold VM_HI; omega) (by omega))
  have mu : ∀ a, a < 2 ^ 64 → 0x56700 ≤ a → gw v1 a = gw s a := fun a h1 h2 => (m1 _).trans (I.mem a h1 (.inr h2))
  have mU : ∀ a, a < 2 ^ 64 → 0x56700 ≤ a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) :=
    fun a h1 h2 => I.mem a h1 (.inr h2)
  rw [r9, r8, m1, m1, mU _ (by omega) (by omega)] at e13
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, add_nat, mU _ (by omega) (by omega), ← add_nat,
    show (BitVec.ofNat 64 8 : Word) = 8#64 from rfl, ebT P.tab nd] at e13
  -- the choice at node `i`
  obtain ⟨y, hy, yl, y2, y3⟩ : ∃ y, gw u (0x50000 + 32 * i + 24) = BitVec.ofNat 64 y ∧ y < (if i < 4 then (s54T nds).room i else 2 ^ 16) ∧
      (i = 2 → y = x1) ∧ (i = 3 → y = x2) := by
    by_cases h4 : 4 ≤ i
    · refine ⟨(gw u (0x50000 + 32 * i + 24)).toNat, by simp, ?_, fun h => by omega, fun h => by omega⟩
      rw [if_neg (by omega)]; exact I.sl i h4 i3 (by omega) le_rfl
    · rcases (by omega : i = 2 ∨ i = 3) with rfl | rfl
      · exact ⟨x1, I.s2 le_rfl, by rw [if_pos (by decide)]; exact P.b2, fun _ => rfl, by omega⟩
      · exact ⟨x2, I.s3 le_rfl, by rw [if_pos (by decide)]; exact P.b3, by omega, fun _ => rfl⟩
  have yb : y < 2 ^ 16 := by split_ifs at yl <;> omega
  have yr : i < 4 → y < (s54T nds).room i := fun h => by rwa [if_pos h] at yl
  have G2 : RegsPreserved pkCl s v2 := G1.trans g2 (by simp) (by decide)
  have r8' : v2.getReg .x8 = BitVec.ofNat 64 i := (g2 .x8 (by decide)).trans r8
  have hA : v2.getReg .x19 + v2.getReg .x8 <<< 5 = BitVec.ofNat 64 (0x50000 + 32 * i) := by
    rw [k19 G2, r8']; exact shl_nat 0x50000 i 5 (by decide)
  have hY : v2.getMem (BitVec.ofNat 64 (0x50000 + 32 * i) + 24#64) = BitVec.ofNat 64 y := by
    rw [m2, m1, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, add_nat]; exact hy
  have hE : v2.getReg .x13 + v2.getMem (v2.getReg .x19 + v2.getReg .x8 <<< 5 + 24#64) * v2.getReg .x18 =
      BitVec.ofNat 64 ((s54T nds).eb i + 24 * y) := by
    rw [hA, hY, e13, k18 G2]; exact mul24 _ _
  have eb2 : (s54T nds).eb i + 24 * y + 24 ≤ 0x770000 := by
    have : (s54T nds).eb i ≤ S54_ENT_HI := by omega
    unfold S54_ENT_HI at this; omega
  have a8 : ∀ z, z % 8 = 0 → BitVec.ofNat 64 z + 8#64 = BitVec.ofNat 64 (z + 8) := fun z _ => add_nat z 8
  obtain ⟨v3, H3, e28, m3⟩ := pR v2 (by rw [p2])
    (by rw [hA, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, add_nat]; exact okW (by omega) (by unfold VM_LO; omega))
    (by rw [hE]; exact okW (by omega) (by unfold VM_LO; omega))
    (by rw [hE, a8 _ (by omega)]; exact okW (by omega) (by unfold VM_LO; omega))
    (by rw [hA]; exact okW (by omega) (by unfold VM_LO; omega))
    (by rw [hA, a8 _ (by omega)]; exact okW (by omega) (by unfold VM_LO; omega))
    (by rw [hA, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, add_nat]; exact okW (by omega) (by unfold VM_LO; omega))
  rw [hE] at e28
  rw [hE, hA, a8 _ (by omega), a8 _ (by omega), show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, add_nat] at m3
  have c3 : (v2.getReg .x8).toNat < (v2.getReg .x20).toNat ↔ i < 412 := by
    rw [r8', k20 G2, tnat (by omega)]; rfl
  have r8_3 : v3.getReg .x8 = BitVec.ofNat 64 i := (H3.keep .x8).trans r8'
  have G3 : RegsPreserved pkCl s v3 := G2.trans H3.regs (by decide) (by decide)
  set E := (s54T nds).eb i + 24 * y with hEdef
  obtain ⟨v4, n4, hn4, R4, p4, g4, w0, w1, w0l, w1l, m4⟩ : ∃ v4 n4, n4 ≤ 6 ∧ SafeSteps s54KgImage v3 n4 n4 v4 ∧ v4.pc = ad MB 75 ∧
      RegsPreserved [.x5, .x6] v3 v4 ∧ ∃ w0 w1 : Word, w0.toNat < 2 ^ 16 ∧ w1.toNat < 2 ^ 16 ∧
      ∀ a, a < 2 ^ 64 → gw v4 a = if i < 412 ∧ a = 0x50000 + 64 * i + 56 then w1 else
        if i < 412 ∧ a = 0x50000 + 64 * i + 24 then w0 else gw v3 a := by
    by_cases ct : i < 412
    · rw [if_pos (c3.2 ct)] at H3
      have hS : v3.getReg .x19 + v3.getReg .x8 <<< 6 = BitVec.ofNat 64 (0x50000 + 64 * i) := by
        rw [k19 G3, r8_3]; exact shl_nat 0x50000 i 6 (by decide)
      obtain ⟨v4, H4, w0, w1, w0l, w1l, m4⟩ := pK v3 H3.pc
        (by rw [hS, show (56#64 : Word) = BitVec.ofNat 64 56 from rfl, add_nat]; exact okW (by omega) (by unfold VM_LO; omega))
        (by rw [hS, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, add_nat]; exact okW (by omega) (by unfold VM_LO; omega))
        (by rw [hS, e28, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl,
            add_nat, add_nat, Ne, ofNat_inj (by omega) (by omega)]; omega)
        (by rw [e28, show (18#64 : Word) = BitVec.ofNat 64 18 from rfl, add_nat]; exact ok_sub_lo (by omega) (by unfold VM_LO; omega))
        (by rw [e28, tnat (by omega)]; omega)
        (by rw [e28, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, add_nat]; exact ok_sub_lo (by omega) (by unfold VM_LO; omega))
      refine ⟨v4, 6, le_rfl, H4.run, H4.pc, H4.regs, w0, w1, w0l, w1l, fun a ha => ?_⟩
      have := m4 (BitVec.ofNat 64 a)
      rw [hS, show (56#64 : Word) = BitVec.ofNat 64 56 from rfl, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl,
        add_nat, add_nat] at this
      have q1 : (BitVec.ofNat 64 a = BitVec.ofNat 64 (0x50000 + 64 * i + 56)) ↔ a = 0x50000 + 64 * i + 56 := ofNat_inj ha (by omega)
      have q2 : (BitVec.ofNat 64 a = BitVec.ofNat 64 (0x50000 + 64 * i + 24)) ↔ a = 0x50000 + 64 * i + 24 := ofNat_inj ha (by omega)
      simp only [q1, q2] at this
      simp only [gw, this, ct, true_and]
    · rw [if_neg (fun h => ct (c3.1 h))] at H3
      exact ⟨v3, 0, by decide, SafeSteps.refl _, H3.pc, fun _ _ => rfl, 0#64, 0#64, by decide, by decide, fun a _ => by simp [ct]⟩
  have r8_4 : v4.getReg .x8 = BitVec.ofNat 64 i := (g4 .x8 (by decide)).trans r8_3
  have G4 : RegsPreserved pkCl s v4 := G3.trans g4 (by decide) (by decide)
  obtain ⟨v5, H5, e8', m5⟩ := pE v4 p4
  have G5 : RegsPreserved pkCl s v5 := G4.trans H5.regs (by decide) (by decide)
  -- memory after the round
  have M3 : ∀ a, a < 2 ^ 64 → gw v3 a = if a = 0x50000 + 32 * i + 16 then 0#64 else if a = 0x50000 + 32 * i + 8 then gw s (E + 8)
      else if a = 0x50000 + 32 * i then gw s E else gw u a := fun a ha => by
    have := m3 (BitVec.ofNat 64 a)
    have q1 : (BitVec.ofNat 64 a = BitVec.ofNat 64 (0x50000 + 32 * i + 16)) ↔ a = 0x50000 + 32 * i + 16 := ofNat_inj ha (by omega)
    have q2 : (BitVec.ofNat 64 a = BitVec.ofNat 64 (0x50000 + 32 * i + 8)) ↔ a = 0x50000 + 32 * i + 8 := ofNat_inj ha (by omega)
    have q3 : (BitVec.ofNat 64 a = BitVec.ofNat 64 (0x50000 + 32 * i)) ↔ a = 0x50000 + 32 * i := ofNat_inj ha (by omega)
    simp only [q1, q2, q3, m2, m1, mU _ (by omega : E + 8 < 2 ^ 64) (by omega), mU _ (by omega : E < 2 ^ 64) (by omega)] at this
    exact this
  have M5 : ∀ a, a < 2 ^ 64 → gw v5 a = if i < 412 ∧ a = 0x50000 + 64 * i + 56 then w1 else
      if i < 412 ∧ a = 0x50000 + 64 * i + 24 then w0 else
      if a = 0x50000 + 32 * i + 16 then 0#64 else if a = 0x50000 + 32 * i + 8 then gw s (E + 8)
      else if a = 0x50000 + 32 * i then gw s E else gw u a := fun a ha => by
    rw [show gw v5 a = gw v4 a from m5 _, m4 a ha, M3 a ha]
  have hpc : v5.pc = ad MB (if i + 1 < 824 then 54 else 78) := by
    rw [H5.pc]; congr 1
    have : (v4.getReg .x8 + 1#64).toNat < (v4.getReg .x20 <<< 1).toNat ↔ i + 1 < 824 := by
      rw [r8_4, k20 G4, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, add_nat, tnat (by omega)]; rfl
    by_cases h : i + 1 < 824
    · rw [if_pos (this.2 h), if_pos h]
    · rw [if_neg (fun h' => h (this.1 h')), if_neg h]
  have r27 : v5.getReg .x27 = v1.getReg .x27 := by
    rw [H5.keep .x27, g4 .x27 (by decide), H3.keep .x27, g2 .x27 (by decide)]
  have r9' : v5.getReg .x9 = v1.getReg .x9 := by
    rw [H5.keep .x9, g4 .x9 (by decide), H3.keep .x9, g2 .x9 (by decide)]
  have en2 := P.en2.1
  have en3 := P.en3.1
  have b2 := P.b2
  have b3 := P.b3
  have r2r : (s54T nds).room 2 ≤ 22528 := (s54_room_le nds ⟨le_rfl, by change 2 < 2 * 412; decide⟩).1
  have r3r : (s54T nds).room 3 ≤ 22528 := (s54_room_le nds ⟨by decide, by change 3 < 2 * 412; decide⟩).1
  obtain ⟨_, _, el2, eh2⟩ := s54_eb_ok nds (i := 2) ⟨le_rfl, by change 2 < 2 * 412; decide⟩
  obtain ⟨_, _, el3, eh3⟩ := s54_eb_ok nds (i := 3) ⟨by decide, by change 3 < 2 * 412; decide⟩
  refine ⟨v5, n1 + 6 + 11 + n4 + 3, n1 + 9 + 14 + n4 + 3, by omega,
    (((H1.run.trans H2).trans H3.run).trans R4).trans H5.run, ⟨hpc, ?_, ⟨k, k1, r27.trans h27, r9'.trans (h9' hk2), hk1, hk2⟩, G5,
    fun a ha hout => ?_, fun m m4' m8 mi im => ?_, fun h => by omega, fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
  · rw [e8', r8_4, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, add_nat]
  · rw [M5 a ha, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact I.mem a ha hout
  · rw [M5 _ (by omega)]
    by_cases hm : m / 2 < i
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact I.sl m m4' m8 hm (by omega)
    · have : m = 2 * i ∨ m = 2 * i + 1 := by omega
      rcases this with rfl | rfl
      · rw [if_neg (by omega), if_pos (by omega)]; exact w0l
      · rw [if_pos (by omega)]; exact w1l
  · have : i = 2 := by omega
    subst this
    rw [M5 _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact I.s3 (by omega)
  · by_cases h2 : i = 2
    · subst h2
      have yy := y2 rfl
      subst yy
      refine ⟨?_, ?_⟩
      · rw [M5 _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        exact en2.1
      · rw [M5 _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        exact en2.2.1
    · obtain ⟨q1, q2⟩ := I.r2 (by omega)
      refine ⟨?_, ?_⟩
      · rw [M5 _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact q1
      · rw [M5 _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact q2
  · by_cases h3 : i = 3
    · subst h3
      have yy := y3 rfl
      subst yy
      refine ⟨?_, ?_⟩
      · rw [M5 _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        exact en3.1
      · rw [M5 _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        exact en3.2.1
    · obtain ⟨q1, q2⟩ := I.r3 (by omega)
      refine ⟨?_, ?_⟩
      · rw [M5 _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact q1
      · rw [M5 _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact q2

theorem pk_loop {nds : List (List Node)} {x1 x2 : Nat} {e2 e3 : PEnt} {s : MachineState} (P : PK0 nds x1 x2 e2 e3 s) :
    ∀ (N i : Nat) (u : MachineState), i + N = 824 → 2 ≤ i → PL nds x1 x2 e2 e3 s u i →
      ∃ v n c, n ≤ 30 * N ∧ SafeSteps s54KgImage u n c v ∧ PL nds x1 x2 e2 e3 s v 824
  | 0, i, u, h, _, I => ⟨u, 0, 0, le_rfl, SafeSteps.refl _, by rw [show i = 824 by omega] at I; exact I⟩
  | N + 1, i, u, h, i2, I => by
    obtain ⟨v, n, c, hn, R, I'⟩ := pk_step P I i2 (by omega)
    obtain ⟨w, n', c', hn', R', I''⟩ := pk_loop P N (i + 1) v (by omega) (by omega) I'
    exact ⟨w, n + n', c + c', by omega, R.trans R', I''⟩

/-- **The pick loop** (ms 51 to the finish): the values of the chosen entries of nodes 2 and 3 go to
`0x50040` and `0x50060`. -/
theorem pickS {nds : List (List Node)} {x1 x2 : Nat} {e2 e3 : PEnt} {s : MachineState} (P : PK0 nds x1 x2 e2 e3 s)
    (hpc : s.pc = ad MB 51) (hsp : s.getReg .x2 = BitVec.ofNat 64 S54_SP_F)
    (h2 : gw s 0x50058 = BitVec.ofNat 64 x1) (h3 : gw s 0x50078 = BitVec.ofNat 64 x2) :
    ∃ t n c, n ≤ 25000 ∧ SafeSteps s54KgImage s n c t ∧ t.pc = S54_PC_kg_finish ∧ RegsPreserved pkCl s t ∧
      (∀ a, a < 2 ^ 64 → (a < 0x50040 ∨ 0x56700 ≤ a) → gw t a = gw s a) ∧
      gw t 0x50040 = nodeLo0 e2.v ∧ gw t 0x50048 = nodeLo1 e2.v ∧
      gw t 0x50060 = nodeLo0 e3.v ∧ gw t 0x50068 = nodeLo1 e3.v := by
  obtain ⟨u, H, e9, e8, e27, m⟩ := pA s hpc
  have I : PL nds x1 x2 e2 e3 s u 2 := by
    refine ⟨by rw [H.pc]; rfl, e8, ⟨1, le_rfl, e27, ?_, by decide, by decide⟩, fun r hr => H.regs r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with rfl | rfl | rfl <;> simp)),
      fun a _ _ => m _, fun m hm _ h _ => by omega, fun _ => (m _).trans h2, fun _ => (m _).trans h3, fun h => by omega, fun h => by omega⟩
    rw [e9, hsp]; rfl
  obtain ⟨v, n, c, hn, R, I'⟩ := pk_loop P 822 2 u rfl le_rfl I
  have pc78 : v.pc = ad MB 78 := by rw [I'.pc]; rfl
  obtain ⟨w, Rw, pw, rw', mw⟩ := s54_jmp_safe (off := 0x324#21) (tgt := S54_PC_kg_finish) (CodeAt.sub codeAt_ms_search 78 1 (by decide)) rfl (by decide) v pc78
  obtain ⟨a1, a2⟩ := I'.r2 (by decide)
  obtain ⟨a3, a4⟩ := I'.r3 (by decide)
  refine ⟨w, 3 + n + 1, 3 + c + 1, by omega, (H.run.trans R).trans Rw, pw, fun r hr => (rw' r).trans (I'.regs r hr),
    fun a h1 h2 => (mw _).trans (I'.mem a h1 h2), (mw _).trans a1, (mw _).trans a2, (mw _).trans a3, (mw _).trans a4⟩


/-! ### Twins loop blocks (ms 36–50) -/

shrincs_block kTS := symRun {} (mS 36 2) 0x1000#64 2
shrincs_block kTA := symRun {} (mS 38 2) 0x1000#64 2
shrincs_block kTH := symRun {} (mS 40 1) 0x1000#64 9
shrincs_block kTI := symRun {} (mS 41 2) 0x1000#64 2
shrincs_block kTL := symRun {} (mS 43 3) 0x1000#64 3
shrincs_block kTB := symRun {} (mS 47 1) 0x1000#64 9
shrincs_block kTE := symRun {} (mS 48 3) 0x1000#64 9

theorem tS (s : MachineState) (hpc : s.pc = ad MB 36) (h0 : OK (s.getReg .x19 + 88#64)) (h1 : OK (s.getReg .x19 + 120#64)) :
    ∃ t, Sp 2 2 38 [] s t ∧ ∀ a, t.getMem a = if a = s.getReg .x19 + 120#64 then s.getReg .x11
      else if a = s.getReg .x19 + 88#64 then s.getReg .x10 else s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kTS rfl (msub 36 2) s hpc (by
      simp only [Result.obligsSafe, kTS.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
      exact ⟨h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩, fun a => ?_⟩
  · rw [SymState.toState_pc]; dsimp only [kTS.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · simp only [SymState.toState_getMem, kTS.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero] <;> rfl

theorem twA (s : MachineState) (hpc : s.pc = ad MB 38) :
    ∃ t, Sp 2 2 40 [.x8, .x27] s t ∧ t.getReg .x8 = 2#64 ∧ t.getReg .x27 = 2#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kTA rfl (msub 38 2) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kTA.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem twH (s : MachineState) (hpc : s.pc = ad MB 40) :
    ∃ t, Sp 1 1 (if s.getReg .x8 = s.getReg .x27 then 41 else 43) [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kTH rfl (msub 40 1) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kTH.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem tI (s : MachineState) (hpc : s.pc = ad MB 41) :
    ∃ t, Sp 2 2 43 [.x9, .x27] s t ∧ t.getReg .x27 = s.getReg .x27 <<< 1 ∧
      t.getReg .x9 = s.getReg .x9 + 64#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kTI rfl (msub 41 2) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kTI.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tL (s : MachineState) (hpc : s.pc = ad MB 43) (h0 : OK (s.getReg .x22 + s.getReg .x8 <<< 5)) :
    ∃ t, Sp 3 3 46 [.x5, .x25] s t ∧ t.getReg .x25 = s.getMem (s.getReg .x22 + s.getReg .x8 <<< 5) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kTL rfl (msub 43 3) s hpc (by
      simp only [Result.obligsSafe, kTL.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, shN 5]
      exact h0), ?_, SymState.regsPreserved rfl s _⟩, ?_, SymState.memEq_of_nil rfl s _⟩
  · rw [SymState.toState_pc]; dsimp only [kTL.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · simp only [SymState.toState_getReg, kTL.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, shN 5, memEval, Addr.eval]

theorem twBr (s : MachineState) (hpc : s.pc = ad MB 47) :
    ∃ t, Sp 1 1 (if s.getReg .x17 = 0#64 then 48 else 79) [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kTB rfl (msub 47 1) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kTB.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem twE (s : MachineState) (hpc : s.pc = ad MB 48) :
    ∃ t, Sp 3 3 (if (s.getReg .x8 + 1#64).toNat < (s.getReg .x20 <<< 1).toNat then 40 else 51) [.x5, .x8] s t ∧
      t.getReg .x8 = s.getReg .x8 + 1#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kTE rfl (msub 48 3) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kTE.res, E.eval, BinOp.eval]; exact pcT (by rw [shN 1]; exact cU _ _) rfl rfl

/-! ### Frames -/

/-- Memory outside `A` is the same. -/
def Fr (A : Nat → Prop) (s u : MachineState) : Prop := ∀ a, a < 2 ^ 64 → ¬ A a → gw u a = gw s a

theorem Fr.trans {A B C : Nat → Prop} {s t u : MachineState} (h : Fr A s t) (h' : Fr B t u) (hA : ∀ a, A a → C a)
    (hB : ∀ a, B a → C a) : Fr C s u := fun a ha hc => (h' a ha fun b => hc (hB a b)).trans (h a ha fun b => hc (hA a b))

theorem Fr.of_eq {A : Nat → Prop} {s u : MachineState} (h : ∀ a, u.getMem a = s.getMem a) : Fr A s u := fun a _ _ => h _

theorem Fr.mono {A B : Nat → Prop} {s u : MachineState} (h : Fr A s u) (hA : ∀ a, A a → B a) : Fr B s u :=
  fun a ha hb => h a ha fun x => hb (hA a x)

/-- Memory that the nodes own. -/
def OwnZ (a : Nat) : Prop := (0x110000 ≤ a ∧ a < 0x116700) ∨ a % 8 = 0 ∧ ((0x190000 ≤ a ∧ a < S54_ENT_HI) ∨ (S54_TAB_LO ≤ a ∧ a < S54_TAB_HI))

/-- What `SEnv` reads. -/
def EnvZ (a : Nat) : Prop := (0x1000 ≤ a ∧ a < 0x1040) ∨ (0x70000 ≤ a ∧ a < 0x7ce00) ∨ (0xfffd30 ≤ a ∧ a < 0xffffb0)

theorem SEnv.fr {nds : List (List Node)} {A : Nat → Prop} {s u : MachineState} (h : SEnv nds s)
    (hr : ∀ r ∈ envRegs, u.getReg r = s.getReg r) (fr : Fr A s u) (hA : ∀ a, A a → ¬ EnvZ a) : SEnv nds u :=
  ⟨(hr _ (by decide)).trans h.sp, (hr _ (by decide)).trans h.gp, (hr _ (by decide)).trans h.s2,
   (hr _ (by decide)).trans h.s3, (hr _ (by decide)).trans h.s4, (hr _ (by decide)).trans h.s5,
   (hr _ (by decide)).trans h.s6, (hr _ (by decide)).trans h.s7,
   fun i hi => by
     have e := h.tab i hi
     rw [show (0xfffd30#64 : Word) = BitVec.ofNat 64 0xfffd30 from rfl, add_nat] at e ⊢
     exact (fr _ (by omega) fun x => hA _ x (.inr (.inr ⟨by omega, by omega⟩))).trans e,
   TipStaged128.frame h.stg fun a h1 h2 _ => fr a (by omega) fun x => hA _ x (.inr (.inl ⟨h1, h2⟩)),
   (fr 0x1008 (by decide) fun x => hA _ x (.inl ⟨by decide, by decide⟩)).trans h.z8,
   (fr 0x1030 (by decide) fun x => hA _ x (.inl ⟨by decide, by decide⟩)).trans h.z48,
   (fr 0x1038 (by decide) fun x => hA _ x (.inl ⟨by decide, by decide⟩)).trans h.z56⟩

theorem lazy_fr {nds : List (List Node)} {c : Ctx} {A : Nat → Prop} {s u : MachineState} (fr : Fr A s u)
    (hA : ∀ a, A a → ¬ OwnZ a) {t : Tr} {i k x rd : Nat} {st : PSt} (f : Fits (s54T nds) c t i k x) (i1 : 1 ≤ i)
    (it : ∀ r, t = .tip r → 2 ≤ i) (la : S54LazyAt (s54T nds) s t i rd st) : S54LazyAt (s54T nds) u t i rd st := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have q : ∀ a, OwnZ a → gw u a = gw s a := fun a ha => fr a (by unfold OwnZ S54_TAB_HI S54_ENT_HI at ha; omega) fun x => hA a x ha
  refine S54LazyAt.mark i1 it la fun j es hj => ?_
  obtain ⟨j1, j2, -⟩ := S54AtE.nd f la hj
  change j < 2 * 412 at j2
  refine ⟨fun z hz => q _ (.inl ⟨by unfold Tab.sa; omega, by unfold Tab.sa; omega⟩), fun hj2 => ?_⟩
  have nd : (s54T nds).Nd j := ⟨hj2, j2⟩
  obtain ⟨rd', N⟩ := S54LazyAt.node (by omega) la hj hj2
  have rm := N.room
  obtain ⟨-, e8, e1, e2⟩ := s54_eb_ok nds nd
  obtain ⟨-, l8, l1, l2⟩ := s54_lb_ok nds nd
  obtain ⟨-, m2, -⟩ := s54_mod_ok nds nd
  refine ⟨fun y hy => ⟨q _ (.inr ⟨by omega, .inl ⟨by omega, by omega⟩⟩), q _ (.inr ⟨by omega, .inl ⟨by omega, by omega⟩⟩),
    .inl (q _ (.inr ⟨by omega, .inl ⟨by omega, by omega⟩⟩))⟩, fun y hy => ?_⟩
  have : (s54T nds).bt j = s54Mod j := rfl
  exact q _ (.inr ⟨by omega, .inr ⟨by omega, by omega⟩⟩)

theorem sub_one {i : Nat} (h : 1 ≤ i) : Sub 1 i := ⟨i.log2, by
  have h1 := Nat.log2_self_le (by omega : i ≠ 0)
  have h2 : i < 2 ^ (i.log2 + 1) := Nat.lt_log2_self
  rw [Nat.pow_succ] at h2
  have := Nat.div_lt_iff_lt_mul (Nat.two_pow_pos i.log2) |>.2 (by omega : i < 2 * 2 ^ i.log2)
  have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos i.log2)).2 (by omega : 1 * 2 ^ i.log2 ≤ i)
  omega⟩

/-- Level registers before node `i`. -/
def LvP (u : MachineState) (i : Nat) : Prop :=
  ∃ k, 1 ≤ k ∧ u.getReg .x27 = BitVec.ofNat 64 (2 ^ k) ∧ u.getReg .x9 = BitVec.ofNat 64 (KG_SP69 + 64 * (k - 1)) ∧
    2 ^ (k - 1) < i ∧ i ≤ 2 ^ k

theorem tw_head {nds : List (List Node)} {u : MachineState} {i : Nat} (hpc : u.pc = ad MB 40)
    (r8 : u.getReg .x8 = BitVec.ofNat 64 i) (L : LvP u i) (i2 : 2 ≤ i) (i3 : i < 824) :
    ∃ v n, n ≤ 3 ∧ Sp n n 43 [.x9, .x27] u v ∧ v.getReg .x9 = BitVec.ofNat 64 ((s54T nds).row i) ∧ (∀ a, v.getMem a = u.getMem a) ∧
      ∃ k, 1 ≤ k ∧ v.getReg .x27 = BitVec.ofNat 64 (2 ^ k) ∧ 2 ^ (k - 1) < i + 1 ∧ i + 1 ≤ 2 ^ k ∧
        v.getReg .x9 = BitVec.ofNat 64 (KG_SP69 + 64 * (k - 1)) := by
  obtain ⟨k, k1, h27, h9, hk1, hk2⟩ := L
  obtain ⟨u1, H1, m1⟩ := twH u hpc
  have kk : k ≤ 10 := by
    by_contra h
    have : 2 ^ 10 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have p64 : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have row : ∀ l, i.log2 = l → (s54T nds).row i = KG_SP69 + 64 * l := fun l h => by
    unfold Tab.row; rw [h]; rfl
  by_cases hi : i = 2 ^ k
  · rw [if_pos (by rw [r8, h27, hi])] at H1
    have H1' : Sp 1 1 41 [] u u1 := ⟨H1.run, H1.pc, H1.regs⟩
    obtain ⟨u2, H2, e27, e9, m2⟩ := tI u1 H1'.pc
    have e9' : u2.getReg .x9 = BitVec.ofNat 64 (KG_SP69 + 64 * k) := by
      rw [e9, H1.regs .x9 (by simp), h9, show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, add_nat]; congr 1
      rcases k with _ | k
      · omega
      · simp only [Nat.add_sub_cancel]; ring
    refine ⟨u2, 3, le_rfl, ⟨H1.run.trans H2.run, H2.pc, H1.regs.trans H2.regs (by simp) (by simp)⟩, ?_, fun a => (m2 a).trans (m1 a), k + 1, by omega, ?_, ?_, ?_, ?_⟩
    · rw [e9', row k ((Nat.log2_eq_iff (by omega)).2 ⟨by omega, by rw [Nat.pow_succ]; omega⟩)]
    · rw [e27, H1.regs .x27 (by simp), h27]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, tnat p64, tnat (by rw [Nat.pow_succ]; omega), Nat.shiftLeft_eq, Nat.pow_succ]
      exact Nat.mod_eq_of_lt (by rw [← Nat.pow_succ]; exact Nat.pow_lt_pow_right (by decide) (by omega))
    · simp only [Nat.add_sub_cancel]; omega
    · rw [Nat.pow_succ]; omega
    · rw [e9']; simp only [Nat.add_sub_cancel]
  · rw [if_neg (by rw [r8, h27, ofNat_inj (by omega) p64]; exact hi)] at H1
    refine ⟨u1, 1, by decide, ⟨H1.run, H1.pc, fun r _ => H1.regs r (by simp)⟩, ?_, m1, k, k1, (H1.regs .x27 (by simp)).trans h27, by omega, by omega,
      (H1.regs .x9 (by simp)).trans h9⟩
    rw [H1.regs .x9 (by simp), h9, row (k - 1) ((Nat.log2_eq_iff (by omega)).2 ⟨by omega, by
        rw [show k - 1 + 1 = k by omega]; omega⟩)]

abbrev twCl : List Reg := [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x25, .x27, .x28,
  .x29, .x30, .x31]

/-- Scratch of `ms_twins`. -/
def TwS (a : Nat) : Prop := (S54_SP_F + 120 ≤ a ∧ a < S54_SP_F + 128) ∨ (0x146000 ≤ a ∧ a < 0x172000) ∨
  (0x58c000 ≤ a ∧ a < 0x5b8000) ∨ (0x190000 ≤ a ∧ a < S54_ENT_HI ∧ a % 8 ≠ 0)

def TwD (a : Nat) : Prop := TwS a ∨ (0x190000 ≤ a ∧ a < S54_ENT_HI)

theorem clog_le {m : Nat} (h : m ≤ 22528) : Nat.clog 2 m * (16 * m + 21) + 36 * m + 14 ≤ 276 * m + 329 := by
  have : Nat.clog 2 m ≤ 15 := Nat.clog_le_of_le_pow (by omega)
  have := Nat.mul_le_mul_right (16 * m + 21) this
  omega

theorem tw_row {nds : List (List Node)} {c : Ctx} {β n k0 : Nat} {tl tr : Tr} {st : PSt}
    (f : Fits (s54T nds) c (.join β n tl tr) 1 k0 0)
    (sm : ∀ j es, S54AtE st 1 j es → 2 ≤ j → es.length ≤ Top.cc (s54T nds) j)
    {u : MachineState} {i : Nat} (E : SEnv nds u) (la : S54LazyAt (s54T nds) u (.join β n tl tr) 1 0 st)
    (i2 : 2 ≤ i) (i3 : i < 824) (hpc : u.pc = ad MB 40) (r8 : u.getReg .x8 = BitVec.ofNat 64 i) (L : LvP u i) :
    ∃ v ns cs, ns ≤ 276 * Top.cc (s54T nds) i + 400 ∧ SafeSteps s54KgImage u ns cs v ∧ RegsPreserved twCl u v ∧ SEnv nds v ∧
      ((v.pc = ad MB (if i + 1 < 824 then 40 else 51) ∧ v.getReg .x8 = BitVec.ofNat 64 (i + 1) ∧ LvP v (i + 1) ∧
          Fr TwS u v ∧ ∀ es, S54AtE st 1 i es → (es.map PEnt.v).Nodup) ∨
        (v.pc = ad MB 79 ∧ S54LazyAt (s54T nds) v (.join β n tl tr) 1 0 st ∧ Fr TwD u v ∧
          ∃ es, S54AtE st 1 i es ∧ ¬ (es.map PEnt.v).Nodup)) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have nd : (s54T nds).Nd i := ⟨i2, by change i < 2 * 412; omega⟩
  obtain ⟨es, he⟩ := S54AtE.ex (j := i) f la (sub_one (i := i) (by omega)) (by change i < 2 * 412; omega)
  obtain ⟨rd, N⟩ := S54LazyAt.node le_rfl la he i2
  have rm := N.room
  have rl := (s54_room_le nds nd).1
  have ccb := sm i es he i2
  obtain ⟨eo, e8, elo, ehi⟩ := s54_eb_ok nds nd
  have hl : i.log2 < 10 := (Nat.log2_lt (by omega)).mpr (by omega)
  have rowv : (s54T nds).row i = 0xfffd30 + 64 * i.log2 := rfl
  obtain ⟨v1, n1, hn1, H1, r9, m1, k, k1, h27, hk1, hk2, h9'⟩ := tw_head (nds := nds) hpc r8 L i2 i3
  have r8_1 : v1.getReg .x8 = BitVec.ofNat 64 i := (H1.regs .x8 (by simp)).trans r8
  have hsa : v1.getReg .x22 + v1.getReg .x8 <<< 5 = BitVec.ofNat 64 (Tab.sa i) := by
    rw [H1.regs .x22 (by simp), E.s6, r8_1, show (0x110000#64 : Word) = BitVec.ofNat 64 0x110000 from rfl,
      shl_nat _ _ 5 (by decide)]
    unfold Tab.sa; congr 1
  obtain ⟨v2, H2, e25, m2⟩ := tL v1 H1.pc (by rw [hsa]; exact okW (by unfold Tab.sa; omega) (by unfold Tab.sa VM_LO; omega))
  rw [hsa, m1, N.cnt] at e25
  obtain ⟨v3, R3, p3, -, x1m, g3, m3⟩ := s54_call_safe (p := ad MB 46) (tgt := S54_PC_ms_twins) (w := 0x724000ef#32)
    (off := 0x724#21) ((show mS 46 1 = [0x724000ef#32] by decide) ▸ msub 46 1) rfl (by decide) v2 H2.pc
  have mm3 : ∀ a, v3.getMem a = u.getMem a := fun a => (m3 a).trans ((m2 a).trans (m1 a))
  have k3 : ∀ r ∉ [Reg.x1, .x5, .x25, .x9, .x27], v3.getReg r = u.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g3 r (by simp [hr]), H2.regs r (by simp [hr]), H1.regs r (by simp [hr])]
  have sp3 : v3.getReg .x2 = BitVec.ofNat 64 S54_SP_F := (k3 _ (by decide)).trans E.sp
  have r9_3 : v3.getReg .x9 = BitVec.ofNat 64 ((s54T nds).row i) := by
    rw [g3 _ (by decide), H2.regs _ (by decide), r9]
  have r8_3 : v3.getReg .x8 = BitVec.ofNat 64 i := (k3 _ (by decide)).trans r8
  have s120 : v3.getReg .x2 + 120#64 = BitVec.ofNat 64 (S54_SP_F + 120) := by
    rw [sp3, show (120#64 : Word) = BitVec.ofNat 64 120 from rfl, add_nat]
  have row8 : v3.getReg .x9 + 8#64 = BitVec.ofNat 64 ((s54T nds).row i + 8) := by
    rw [r9_3, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, add_nat]
  have ma : (MS_SA : Nat) = 0x146000 := rfl
  have mb : (MS_SB : Nat) = 0x58c000 := rfl
  obtain ⟨v4, n4, c4, hn4, -, R4, p4, x17, ents, g4, o4⟩ := s54_ms_twins_safe v3 p3 ((s54T nds).eb i) es.length (by omega)
    (by rw [s120]; exact ok_hi (by unfold S54_SP_F KG_SP69; omega) (by unfold S54_SP_F KG_SP69 VM_HI; omega) (by unfold S54_SP_F KG_SP69; omega))
    (by rw [s120, tnat (by unfold S54_SP_F KG_SP69; omega)]; unfold S54_SP_F KG_SP69 VM_HI; omega)
    (by rw [r9_3]; exact ok_hi (by omega) (by unfold VM_HI; omega) (by omega))
    (by rw [row8]; exact ok_hi (by omega) (by unfold VM_HI; omega) (by omega))
    (by rw [r9_3, s120, Ne, ofNat_inj (by omega) (by unfold S54_SP_F KG_SP69; omega)]; unfold S54_SP_F KG_SP69; omega)
    (by rw [row8, s120, Ne, ofNat_inj (by omega) (by unfold S54_SP_F KG_SP69; omega)]; unfold S54_SP_F KG_SP69; omega)
    (by rw [r9_3, r8_3, mm3, mm3]; exact ebT E.tab nd)
    ((g3 _ (by decide)).trans e25)
    ⟨by rw [ma], by rw [mb], e8, by unfold S54_ENT_HI at ehi; omega, by omega, by unfold S54_ENT_HI at ehi; omega,
      by omega, by omega, by unfold S54_ENT_HI at ehi; omega⟩
  have pc4 : v4.pc = ad MB 47 := by
    rw [p4, x1m]; unfold ad; rw [BitVec.add_assoc]; rfl
  have mm : ∀ a, v3.getMem a = u.getMem a := mm3
  have N3 : EntsAt v3 ((s54T nds).eb i) es := fun y hy => by
    have := N.ents y hy
    unfold EntAt Val Sr.lw at this ⊢
    simpa only [mm] using this
  have k4 : ∀ r ∉ twCl, v4.getReg r = u.getReg r := fun r hr => by
    have s1 : ∀ r ∈ leafClob, r ∈ twCl := by decide
    have s2 : ∀ r ∈ [Reg.x1, .x5, .x25, .x9, .x27], r ∈ twCl := by decide
    rw [g4 r (fun h => hr (s1 r h)), k3 r (fun h => hr (s2 r h))]
  -- memory of `ms_twins`, outside the entries of node `i`
  have oo : ∀ a, a < 2 ^ 64 → ¬ TwS a → (a < (s54T nds).eb i ∨ (s54T nds).eb i + 24 * es.length ≤ a) → gw v4 a = gw u a :=
    fun a ha h1 h2 => by
      refine (o4 _ ?_).trans (mm _)
      rw [s120, tnat (by unfold S54_SP_F KG_SP69; omega), tnat ha]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ma, mb]
      unfold TwS at h1
      unfold S54_SP_F KG_SP69 at h1 ⊢
      omega
  have nd' : (∃ j < es.length, Dup (keyAt v3 ((s54T nds).eb i)) es.length j) ↔ ¬ (es.map PEnt.v).Nodup := by
    rw [Top.nodup_iff]; push Not
    exact ⟨fun ⟨j, hj, d⟩ => ⟨j, hj, (Top.dup_iff N3 hj).1 d⟩, fun ⟨j, hj, d⟩ => ⟨j, hj, (Top.dup_iff N3 hj).2 d⟩⟩
  have cost := clog_le (m := es.length) (by omega)
  obtain ⟨v5, H5, m5⟩ := twBr v4 pc4
  have G5 : RegsPreserved twCl u v5 := fun r hr => (H5.regs r (by simp)).trans (k4 r hr)
  have E5 : ∀ {A : Nat → Prop}, Fr A u v5 → (∀ a, A a → ¬ EnvZ a) → SEnv nds v5 := fun fr hA =>
    E.fr (fun r hr => G5 r (by revert r; decide)) fr hA
  by_cases d : ∃ j < es.length, Dup (keyAt v3 ((s54T nds).eb i)) es.length j
  · -- a twin: to `m2_start`
    rw [if_pos d] at x17
    rw [x17, if_neg (by decide)] at H5
    have fr : Fr TwD u v5 := fun a ha hn => by
      rw [show gw v5 a = gw v4 a from m5 _]
      exact oo a ha (fun h => hn (.inl h)) (by unfold TwD at hn; omega)
    have keepE : ∀ a, a % 8 = 0 → 0x190000 ≤ a → a < S54_ENT_HI → (a < (s54T nds).eb i ∨ (s54T nds).eb i + 24 * es.length ≤ a) →
        gw v5 a = gw u a := fun a h8 h1 h2 h3 => by
      rw [show gw v5 a = gw v4 a from m5 _]
      exact oo a (by unfold S54_ENT_HI at h2; omega) (by unfold TwS S54_SP_F KG_SP69; unfold S54_ENT_HI at h2; omega) h3
    have keepT : ∀ a, S54_TAB_LO ≤ a → a < S54_TAB_HI → gw v5 a = gw u a := fun a h1 h2 =>
      fr a (by unfold S54_TAB_HI at h2; omega) (by unfold TwD TwS S54_SP_F KG_SP69 S54_ENT_HI; unfold S54_TAB_LO S54_TAB_HI at *; omega)
    have LA : S54LazyAt (s54T nds) v5 (.join β n tl tr) 1 0 st := S54LazyAt.mark le_rfl (fun r h => by cases h) la fun j es' hj => by
      obtain ⟨j1, j2, -⟩ := S54AtE.nd f la hj
      change j < 2 * 412 at j2
      refine ⟨fun z hz => fr _ (by unfold Tab.sa; omega) (by unfold TwD TwS Tab.sa S54_SP_F KG_SP69 S54_ENT_HI; omega), fun hj2 => ?_⟩
      have ndj : (s54T nds).Nd j := ⟨hj2, j2⟩
      obtain ⟨rd', N'⟩ := S54LazyAt.node le_rfl la hj hj2
      have rj := N'.room
      obtain ⟨-, b8, b0, b1⟩ := s54_eb_ok nds ndj
      obtain ⟨-, l8, l0, l1⟩ := s54_lb_ok nds ndj
      obtain ⟨-, mo, -⟩ := s54_mod_ok nds ndj
      have hbt : (s54T nds).bt j = s54Mod j := rfl
      have lbS : ∀ y < (s54T nds).bt j, gw v5 ((s54T nds).lb j + 8 * y) = gw u ((s54T nds).lb j + 8 * y) :=
        fun y hy => keepT _ (by omega) (by omega)
      by_cases ji : j = i
      · subst ji
        have le : es'.length = es.length := by
          have q := congrArg BitVec.toNat (N'.cnt.symm.trans N.cnt)
          rwa [tnat (by omega), tnat (by omega)] at q
        have N3' : EntsAt v3 ((s54T nds).eb j) es' := fun y hy => by
          have := N'.ents y hy
          unfold EntAt Val Sr.lw at this ⊢
          simpa only [mm] using this
        refine ⟨fun y hy => ?_, lbS⟩
        obtain ⟨t0, t1, t2⟩ := ents y (by omega)
        refine ⟨(m5 _).trans (t0.trans (mm _)), (m5 _).trans (t1.trans (mm _)), ?_⟩
        rw [show v5.getMem _ = v4.getMem _ from m5 _]
        by_cases dy : Dup (keyAt v3 ((s54T nds).eb j)) es.length y
        · rw [if_pos dy, mm] at t2
          exact .inr ⟨t2, (Top.dup_iff N3' hy).1 (by rwa [le])⟩
        · rw [if_neg dy, mm] at t2
          exact .inl t2
      · have own : ∀ a, (s54T nds).eb j ≤ a → a < (s54T nds).eb j + 24 * (s54T nds).room j →
            a < (s54T nds).eb i ∨ (s54T nds).eb i + 24 * es.length ≤ a := fun a h1 h2 => by
          by_contra hh
          exact ji (s54T_sep nds j i a (by omega) (by omega) (by omega) (by omega) (.inr ⟨ndj, .inl ⟨h1, h2⟩⟩)
            (.inr ⟨nd, .inl ⟨by omega, by omega⟩⟩))
        refine ⟨fun y hy => ⟨keepE _ (by omega) (by omega) (by omega) (own _ (by omega) (by omega)),
          keepE _ (by omega) (by omega) (by omega) (own _ (by omega) (by omega)),
          .inl (keepE _ (by omega) (by omega) (by omega) (own _ (by omega) (by omega)))⟩, lbS⟩
    refine ⟨v5, n1 + 3 + 1 + n4 + 1, _, by omega, (((H1.run.trans H2.run).trans R3).trans R4).trans H5.run, G5,
      E5 fr fun a h => by unfold TwD TwS EnvZ S54_SP_F KG_SP69 S54_ENT_HI at *; omega, .inr ⟨H5.pc, LA, fr, es, he, nd'.1 d⟩⟩
  · rw [if_neg d] at x17
    rw [x17, if_pos rfl] at H5
    obtain ⟨v6, H6, e8', m6⟩ := twE v5 H5.pc
    have G6 : RegsPreserved twCl u v6 := fun r hr => (H6.regs r (fun h => hr (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide))).trans (G5 r hr)
    have fr : Fr TwS u v6 := fun a ha hn => by
      rw [show gw v6 a = gw v4 a from (m6 _).trans (m5 _)]
      by_cases hin : (s54T nds).eb i ≤ a ∧ a < (s54T nds).eb i + 24 * es.length
      · have a8 : a % 8 = 0 := by unfold TwS S54_SP_F KG_SP69 S54_ENT_HI at hn; unfold S54_ENT_HI at ehi; omega
        obtain ⟨y, z, hz, rfl⟩ : ∃ y z, (z = 0 ∨ z = 8 ∨ z = 16) ∧ a = (s54T nds).eb i + 24 * y + z :=
          ⟨(a - (s54T nds).eb i) / 24, (a - (s54T nds).eb i) % 24, by omega, by omega⟩
        have hy : y < es.length := by omega
        obtain ⟨t0, t1, t2⟩ := ents y hy
        rw [if_neg (fun h => d ⟨y, hy, h⟩)] at t2
        rcases hz with rfl | rfl | rfl
        · exact t0.trans (mm _)
        · exact t1.trans (mm _)
        · exact t2.trans (mm _)
      · exact oo a ha hn (by omega)
    have r8_5 : v5.getReg .x8 = BitVec.ofNat 64 i := (H5.regs .x8 (by simp)).trans ((g4 .x8 (by decide)).trans r8_3)
    have r20 : v5.getReg .x20 = 412#64 := (G5 _ (by decide)).trans E.s4
    refine ⟨v6, n1 + 3 + 1 + n4 + 1 + 3, _, by omega, ((((H1.run.trans H2.run).trans R3).trans R4).trans H5.run).trans H6.run, G6,
      E.fr (fun r hr => G6 r (by revert r; decide)) fr (fun a h => by unfold TwS EnvZ S54_SP_F KG_SP69 S54_ENT_HI at *; omega),
      .inl ⟨?_, by rw [e8', r8_5, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, add_nat], ⟨k, k1, ?_, ?_, hk1, hk2⟩, fr,
        fun es' he' => ?_⟩⟩
    · rw [H6.pc]; congr 1
      have : (v5.getReg .x8 + 1#64).toNat < (v5.getReg .x20 <<< 1).toNat ↔ i + 1 < 824 := by
        rw [r8_5, r20, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, add_nat, tnat (by omega)]; rfl
      by_cases h : i + 1 < 824
      · rw [if_pos (this.2 h), if_pos h]
      · rw [if_neg (fun h' => h (this.1 h')), if_neg h]
    · rw [H6.keep .x27, H5.regs .x27 (by simp), g4 .x27 (by decide), g3 .x27 (by decide), H2.regs .x27 (by decide), h27]
    · rw [H6.keep .x9, H5.regs .x9 (by simp), g4 .x9 (by decide), g3 .x9 (by decide), H2.regs .x9 (by decide), h9']
    · obtain ⟨rd', N'⟩ := S54LazyAt.node le_rfl la he' i2
      have le : es'.length = es.length := by
        have rn' := N'.room
        have q := congrArg BitVec.toNat (N'.cnt.symm.trans N.cnt)
        rwa [tnat (by omega), tnat (by omega)] at q
      have N3' : EntsAt v3 ((s54T nds).eb i) es' := fun y hy => by
        have := N'.ents y hy
        unfold EntAt Val Sr.lw at this ⊢
        simpa only [mm] using this
      rw [Top.nodup_iff]
      intro y hy ty
      exact d ⟨y, by omega, by have := (Top.dup_iff N3' hy).2 ty; rwa [le] at this⟩

def twB : Nat → Nat → Nat
  | 0, _ => 0
  | N + 1, i => 276 * Top.cc (s54T []) i + 400 + twB N (i + 1)

set_option maxRecDepth 100000 in
theorem twB_le : twB 822 2 ≤ 17000000 := by decide +kernel

theorem fr_refl {A : Nat → Prop} {s : MachineState} : Fr A s s := fun _ _ _ => rfl

theorem tw_loop {nds : List (List Node)} {c : Ctx} {β n k0 : Nat} {tl tr : Tr} {st : PSt}
    (f : Fits (s54T nds) c (.join β n tl tr) 1 k0 0)
    (sm : ∀ j es, S54AtE st 1 j es → 2 ≤ j → es.length ≤ Top.cc (s54T nds) j) :
    ∀ (N i : Nat) (u : MachineState), i + N = 824 → 2 ≤ i → SEnv nds u → S54LazyAt (s54T nds) u (.join β n tl tr) 1 0 st →
      u.pc = ad MB (if i < 824 then 40 else 51) → u.getReg .x8 = BitVec.ofNat 64 i → LvP u i →
      ∃ v ns cs, ns ≤ twB N i ∧ SafeSteps s54KgImage u ns cs v ∧ RegsPreserved twCl u v ∧ SEnv nds v ∧
        ((v.pc = ad MB 51 ∧ Fr TwS u v ∧ ∀ j, i ≤ j → j < 824 → ∀ es, S54AtE st 1 j es → (es.map PEnt.v).Nodup) ∨
         (v.pc = ad MB 79 ∧ S54LazyAt (s54T nds) v (.join β n tl tr) 1 0 st ∧ Fr TwD u v ∧
           ∃ j es, 2 ≤ j ∧ S54AtE st 1 j es ∧ ¬ (es.map PEnt.v).Nodup))
  | 0, i, u, h, _, E, la, hpc, _, _ => ⟨u, 0, 0, le_rfl, SafeSteps.refl _, fun _ _ => rfl, E,
      .inl ⟨by rw [hpc, if_neg (by omega)], fr_refl, fun j j1 j2 => by omega⟩⟩
  | N + 1, i, u, h, i2, E, la, hpc, r8, L => by
    rw [if_pos (by omega)] at hpc
    obtain ⟨v, ns, cs, hn, R, G, E', res⟩ := tw_row f sm E la i2 (by omega) hpc r8 L
    have cc_eq : Top.cc (s54T nds) i = Top.cc (s54T []) i := rfl
    rcases res with ⟨pv, r8', L', fr, nd⟩ | ⟨pv, la', fr, es, he, nd⟩
    · have la' := lazy_fr fr (fun a h1 h2 => by unfold TwS OwnZ S54_SP_F KG_SP69 S54_ENT_HI S54_TAB_LO S54_TAB_HI at *; omega)
        f le_rfl (fun r h => by cases h) la
      obtain ⟨w, ns', cs', hn', R', G', E'', res'⟩ := tw_loop f sm N (i + 1) v (by omega) (by omega) E' la' pv r8' L'
      refine ⟨w, ns + ns', cs + cs', by unfold twB; rw [← cc_eq]; omega, R.trans R', G.trans G' (by simp) (by simp), E'', ?_⟩
      rcases res' with ⟨pw, fw, nd'⟩ | ⟨pw, lw, fw, x⟩
      · refine .inl ⟨pw, fr.trans fw (fun _ h => h) (fun _ h => h), fun j j1 j2 => ?_⟩
        rcases Nat.eq_or_lt_of_le j1 with rfl | l
        · exact nd
        · exact nd' j l j2
      · exact .inr ⟨pw, lw, fr.trans fw (fun _ h => .inl h) (fun _ h => h), x⟩
    · exact ⟨v, ns, cs, by unfold twB; rw [← cc_eq]; omega, R, G, E', .inr ⟨pv, la', fr, i, es, i2, he, nd⟩⟩


/-! ### Entry (ms 0–10) -/

shrincs_block kEN := symRun {} (mS 0 11) 0x1000#64 11

theorem enS (s : MachineState) (hpc : s.pc = ad MB 0) (h0 : OK (s.getReg .x2)) (h1 : OK (s.getReg .x2 + 8#64)) :
    ∃ t, Sp 11 11 17 [.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24] s t ∧
      t.getReg .x2 = s.getReg .x2 + 0xffffffffffffff70#64 ∧ t.getReg .x9 = s.getReg .x2 ∧
      t.getReg .x18 = 24#64 ∧ t.getReg .x19 = 0x50000#64 ∧ t.getReg .x20 = s.getMem (s.getReg .x2) ∧
      t.getReg .x21 = s.getMem (s.getReg .x2 + 8#64) ∧ t.getReg .x23 = s.getMem (s.getReg .x2) >>> 1 ∧
      t.getReg .x22 = 0x110000#64 ∧ t.getReg .x8 = 1#64 ∧ t.getReg .x24 = 0x110020#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kEN rfl (msub 0 11) s hpc (by
      simp only [Result.obligsSafe, kEN.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
      exact ⟨h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, SymState.memEq_of_nil rfl s _⟩
  · rw [SymState.toState_pc]; dsimp only [kEN.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  all_goals simp only [SymState.toState_getReg, kEN.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, memEval, Addr.eval, shN 1]

/-! ### `m2_start` / `m2_up` blocks -/

shrincs_block kG1 := symRun {} (mS 79 3) 0x1000#64 9
shrincs_block kG2 := symRun {} (mS 82 3) 0x1000#64 9
shrincs_block kU1 := symRun {} (mS 249 3) 0x1000#64 9
shrincs_block kU2 := symRun {} (mS 252 5) 0x1000#64 9

theorem gS1 (s : MachineState) (hpc : s.pc = ad MB 79) :
    ∃ t, Sp 3 3 (if ¬ (1#64 : Word).toNat < (s.getReg .x20).toNat then 85 else 82) [.x8, .x9] s t ∧ t.getReg .x8 = 1#64 ∧
      t.getReg .x9 = s.getReg .x2 + 144#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kG1 rfl (msub 79 3) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kG1.res, E.eval, CmpOp.eval]; exact pcT (cV _ _) rfl rfl

theorem gS2 (s : MachineState) (hpc : s.pc = ad MB 82) :
    ∃ t, Sp 3 3 81 [.x8, .x9] s t ∧ t.getReg .x8 = s.getReg .x8 <<< 1 ∧
      t.getReg .x9 = s.getReg .x9 + 64#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kG2 rfl (msub 82 3) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kG2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem uS1 (s : MachineState) (hpc : s.pc = ad MB 249) :
    ∃ t, Sp 3 3 (if s.getReg .x8 &&& 1#64 = 0#64 then 81 else 252) [.x5, .x8] s t ∧ t.getReg .x8 = s.getReg .x8 + 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kU1 rfl (msub 249 3) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kU1.res, E.eval, CmpOp.eval, BinOp.eval]; exact pcT (cE _ _) rfl rfl

theorem uS2 (s : MachineState) (hpc : s.pc = ad MB 252) :
    ∃ t, Sp 5 5 (if (s.getReg .x8 + 18446744073709551615#64) >>> 1 = 1#64 then 257 else 100) [.x5, .x8, .x9] s t ∧
      t.getReg .x8 = (s.getReg .x8 + 18446744073709551615#64) >>> 1 ∧ t.getReg .x9 = s.getReg .x9 + 18446744073709551552#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kU2 rfl (msub 252 5) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    ?_, ?_, SymState.memEq_of_nil rfl s _⟩
  · rw [SymState.toState_pc]; dsimp only [kU2.res, E.eval, CmpOp.eval, BinOp.eval]
    exact pcF (by rw [shN 1]; exact cN _ _) rfl rfl
  all_goals simp only [SymState.toState_getReg, kU2.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, shN 1]

/-! ### Root scan blocks (ms 257–278) -/

shrincs_block kR1 := symRun {} (mS 257 1) 0x1000#64 1
shrincs_block kR2 := symRun {} (mS 259 1) 0x1000#64 1
shrincs_block kR3 := symRun {} (mS 260 1) 0x1000#64 9
shrincs_block kR4 := symRun {} (mS 261 1) 0x1000#64 1
shrincs_block kR5 := symRun {} (mS 263 6) 0x1000#64 6
shrincs_block kR6 := symRun { noAlias := true } (mS 270 8) 0x1000#64 9

theorem wu_lo {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (UnOp.ld LoadKind.wu 0).eval (BitVec.ofNat 64 (a + 2 ^ 32 * b)) = BitVec.ofNat 64 a := by
  show (extractWord32 _ (0 / 4)).zeroExtend 64 = _
  rw [Nat.mul_comm]; exact extractWord32_0_ofNat ha hb

theorem hu_fld (w : Word) : ((UnOp.ld LoadKind.hu 6).eval w).toNat = w.toNat / 2 ^ 48 % 2 ^ 16 := by
  show ((extractHalfword w (6 / 2)).zeroExtend 64).toNat = _
  rw [extractHalfword_zeroExtend_toNat]

theorem rS1 (s : MachineState) (hpc : s.pc = ad MB 257) :
    ∃ t, Sp 1 1 258 [.x28] s t ∧ t.getReg .x28 = 2#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kR1 rfl (msub 257 1) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kR1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem rS2 (s : MachineState) (hpc : s.pc = ad MB 259) (h0 : (s.getReg .x5).toNat % 8 = 0)
    (h1 : ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe.safeAccessValid (s.getReg .x5) 4 = true) :
    ∃ t, Sp 1 1 260 [.x27] s t ∧ t.getReg .x27 = (UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x5)) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kR2 rfl (msub 259 1) s hpc (by
      simp only [Result.obligsSafe, kR2.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
      exact ⟨h0, h1⟩), ?_, SymState.regsPreserved rfl s _⟩, ?_, SymState.memEq_of_nil rfl s _⟩
  · rw [SymState.toState_pc]; dsimp only [kR2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · simp only [SymState.toState_getReg, kR2.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, memEval, Addr.eval]

theorem rS3 (s : MachineState) (hpc : s.pc = ad MB 260) :
    ∃ t, Sp 1 1 (if s.getReg .x27 = 0#64 then 279 else 261) [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kR3 rfl (msub 260 1) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kR3.res, E.eval, CmpOp.eval]; exact pcT (cE _ _) rfl rfl

theorem rS4 (s : MachineState) (hpc : s.pc = ad MB 261) :
    ∃ t, Sp 1 1 262 [.x10] s t ∧ t.getReg .x10 = s.getReg .x27 + 18446744073709551615#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kR4 rfl (msub 261 1) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kR4.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem rS5 (s : MachineState) (hpc : s.pc = ad MB 263) (h0 : OK (s.getReg .x10)) (h1 : OK (s.getReg .x9 + 88#64)) :
    ∃ t, Sp 6 6 269 [.x28, .x30, .x31] s t ∧ t.getReg .x28 = 3#64 ∧
      t.getReg .x30 = (s.getMem (s.getReg .x10) &&& (s.getMem (s.getReg .x9 + 88#64) + 18446744073709551615#64)) <<< 3 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kR5 rfl (msub 263 6) s hpc (by
      simp only [Result.obligsSafe, kR5.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
      first | exact ⟨h1, h0⟩ | exact ⟨h0, h1⟩), ?_, SymState.regsPreserved rfl s _⟩, (rfl), ?_, SymState.memEq_of_nil rfl s _⟩
  · rw [SymState.toState_pc]; dsimp only [kR5.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · simp only [SymState.toState_getReg, kR5.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, memEval, Addr.eval, shN 3]

theorem rS6 (s : MachineState) (hpc : s.pc = ad MB 270)
    (h0 : s.getReg .x10 + 16#64 ≠ s.getReg .x19 + 120#64) (h1 : s.getReg .x10 + 16#64 ≠ s.getReg .x19 + 88#64)
    (h2 : (s.getReg .x10).toNat % 8 = 0)
    (h3 : ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe.safeAccessValid (s.getReg .x10 + 22#64) 2 = true)
    (h4 : OK (s.getReg .x19 + 88#64)) (h5 : OK (s.getReg .x19 + 120#64))
    (h6 : (s.getReg .x5 + s.getReg .x30).toNat % 8 = 0)
    (h7 : ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe.safeAccessValid (s.getReg .x5 + s.getReg .x30) 4 = true) :
    ∃ t, Sp 8 8 (if (UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x5 + s.getReg .x30)) = 0#64 then 260 else 278)
        [.x5, .x6, .x11, .x27] s t ∧
      t.getReg .x27 = (UnOp.ld LoadKind.hu 6).eval (s.getMem (s.getReg .x10 + 16#64)) ∧
      ∀ a, t.getMem a = if a = s.getReg .x19 + 88#64 then s.getReg .x27 + 18446744073709551615#64
        else if a = s.getReg .x19 + 120#64 then
          (UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x5 + s.getReg .x30)) + 18446744073709551615#64
        else s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kR6 rfl (msub 270 8) s hpc (by
      simp only [Result.obligsSafe, kR6.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
      exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩), ?_, SymState.regsPreserved rfl s _⟩, ?_, fun a => ?_⟩
  · rw [SymState.toState_pc]; dsimp only [kR6.res, E.eval, CmpOp.eval]; exact pcT (cE _ _) rfl rfl
  · simp only [SymState.toState_getReg, kR6.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, memEval, Addr.eval]
  · simp only [SymState.toState_getMem, kR6.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]; rfl

/-- `ms_ub_head` called at word `k`. -/
theorem callHead {k : Nat} (hk : k < 279) {w : BitVec 32} {off : BitVec 21}
    (hw : mS k 1 = [w]) (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (ht : ad MB k + signExtend21 off = S54_PC_ms_ub_head) (s : MachineState) (hpc : s.pc = ad MB k)
    (h0 : OK (s.getReg .x9 + 104#64)) (h1 : OK (s.getReg .x9 + 120#64)) :
    ∃ t, SafeSteps s54KgImage s 6 6 t ∧ t.pc = ad MB (k + 1) ∧
      t.getReg .x5 = s.getReg .x28 <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64) + s.getMem (s.getReg .x9 + 120#64) ∧
      RegsPreserved [.x1, .x5, .x6, .x7] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u, h1', p1, _, r1, g1, m1⟩ := s54_call_safe (hw ▸ msub k 1 (by omega)) hd ht s hpc
  obtain ⟨v, h2, p2, e2, g2, m2⟩ := s54_ms_ub_head_safe u p1 (by rw [g1 _ (by decide)]; exact h0)
    (by rw [g1 _ (by decide)]; exact h1)
  refine ⟨v, h1'.trans h2, by rw [p2, r1]; unfold ad; rw [BitVec.add_assoc, ad8, Nat.mul_succ], ?_, ?_, fun a => (m2 a).trans (m1 a)⟩
  · rw [e2, g1 _ (by decide), g1 _ (by decide), m1, m1]
  · exact g1.trans g2 (by simp) (by simp)

/-- `ms_kids` called at word 262. -/
theorem callKids (s : MachineState) (hpc : s.pc = ad MB 262) (h18 : s.getReg .x18 = 24#64)
    (h0 : OK (s.getReg .x9 + 64#64)) (h1 : OK (s.getReg .x9 + 72#64)) :
    ∃ t, SafeSteps s54KgImage s 12 21 t ∧ t.pc = ad MB 263 ∧
      t.getReg .x10 = s.getReg .x8 <<< 1 * s.getMem (s.getReg .x9 + 72#64) + s.getMem (s.getReg .x9 + 64#64) +
        s.getReg .x10 * 24#64 ∧
      RegsPreserved [.x1, .x6, .x10, .x11, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u, h1', p1, _, r1, g1, m1⟩ := s54_call_safe (p := ad MB 262) (tgt := S54_PC_ms_kids) (w := 0x1f0000ef#32)
    (off := 0x1f0#21) ((show mS 262 1 = [0x1f0000ef#32] by decide) ▸ msub 262 1) rfl (by decide) s hpc
  obtain ⟨v, h2, p2, e2, -, g2, m2⟩ := s54_ms_kids_safe u p1 ((g1 _ (by decide)).trans h18)
    (by rw [g1 _ (by decide)]; exact h0) (by rw [g1 _ (by decide)]; exact h1)
  refine ⟨v, h1'.trans h2, by rw [p2, r1]; unfold ad; rw [BitVec.add_assoc]; rfl, ?_, ?_, fun a => (m2 a).trans (m1 a)⟩
  · rw [e2, g1 _ (by decide), g1 _ (by decide), g1 _ (by decide), m1, m1]
  · exact g1.trans g2 (by simp) (by simp)


/-! ### Root scan (ms 257–278) -/

theorem w13 : s54W 1 3 = 524288#64 := by decide
theorem n15 : s54N 1 5 = 22 := by decide
theorem mod2 : s54Mod 2 = 524288 := by decide
theorem mod3 : s54Mod 3 = 524288 := by decide

abbrev rtCl : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x27, .x28, .x29, .x30, .x31]

/-- The two words the root scan writes. -/
def RtW (a : Nat) : Prop := a = 0x50058 ∨ a = 0x50078

/-- What the root scan reads (in the state `s` at ms 257). -/
structure RootIn (nds : List (List Node)) (l r : PSt) (ul ur : List Nat) (s : MachineState) : Prop where
  env : SEnv nds s
  r8 : s.getReg .x8 = 1#64
  r9 : s.getReg .x9 = BitVec.ofNat 64 KG_SP69
  e2 : EntsAt s ((s54T nds).eb 2) l.es
  e3 : EntsAt s ((s54T nds).eb 3) r.es
  l2 : l.es.length ≤ (s54T nds).room 2
  l3 : r.es.length ≤ (s54T nds).room 3
  u2 : Bkt 48 s ((s54T nds).ub 2) ((s54T nds).eb 2) ul
  u3 : S54Bkts 48 s ((s54T nds).ub 3) ((s54T nds).eb 3) ((s54T nds).bt 3) r.es ur
  ul : ∀ j ∈ ul, j < l.es.length
  ur : ∀ j ∈ ur, j < r.es.length

theorem lo_mod (v : Node) : (nodeLo0 v &&& (524288#64 + 18446744073709551615#64)).toNat = v.toNat % 524288 := by
  rw [BitVec.toNat_and, show (524288#64 + 18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 19 - 1) by decide,
    tnat (by decide), Nat.and_two_pow_sub_one_eq_mod]
  unfold nodeLo0
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 19 ∣ 2 ^ 64)]; rfl

theorem hd1_lt {L : List Nat} {n : Nat} (h : ∀ x ∈ L, x < n) : hd1 L ≤ n := by
  cases L with
  | nil => simp [hd1]
  | cons x L => simp only [hd1]; exact h x (List.mem_cons_self ..)

theorem hd1_rev_lt {L : List Nat} {n : Nat} (h : ∀ x ∈ L, x < n) : hd1 L.reverse ≤ n :=
  hd1_lt fun x hx => h x (List.mem_reverse.1 hx)

theorem pairs_cons (b : Nat) (l r : PSt) (x : Nat) (L R : List Nat) :
    pairsP b l r (x :: L) R = (R.filter fun y => agree b (l.at' x) (r.at' y)).map (fun y => (x, y)) ++ pairsP b l r L R := by
  simp [pairsP, List.flatMap_cons]

theorem filt_res (b : Nat) (l r : PSt) (x : Nat) (R : List Nat) :
    (R.filter fun y => agree b (l.at' x) (r.at' y)) = inResidue b r.es R ((l.at' x).toNat % b) := by
  unfold inResidue agree PSt.at'
  congr 1; funext y
  exact Bool.beq_comm

theorem sub1 (x : Nat) (h : x + 1 < 2 ^ 64) : BitVec.ofNat 64 (x + 1) + 18446744073709551615#64 = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, tnat h, tnat (show x < 2 ^ 64 by omega)]
  show (x + 1 + 18446744073709551615) % 2 ^ 64 = x
  omega

theorem rootL {nds : List (List Node)} {l r : PSt} {ul ur : List Nat} {s : MachineState} (I : RootIn nds l r ul ur s) :
    ∀ (L : List Nat) (v : MachineState), v.pc = ad MB 260 → v.getReg .x27 = BitVec.ofNat 64 (hd1 L) →
      Chain 48 s ((s54T nds).eb 2) L → (∀ j ∈ L, j < l.es.length) → (∀ q ∉ rtCl, v.getReg q = s.getReg q) → Fr RtW s v →
      ∃ w ns cs, ns ≤ 34 * L.length + 2 ∧ SafeSteps s54KgImage v ns cs w ∧ RegsPreserved rtCl v w ∧ Fr RtW s w ∧
        ((pairsP 524288 l r L ur = [] ∧ w.pc = S54_PC_kg_finish) ∨
         (∃ x y P, pairsP 524288 l r L ur = (x, y) :: P ∧ w.pc = ad MB 51 ∧
            gw w 0x50058 = BitVec.ofNat 64 x ∧ gw w 0x50078 = BitVec.ofNat 64 y))
  | [], v, hpc, h27, _, _, _, fr => by
    obtain ⟨w, H, m⟩ := rS3 v hpc
    rw [if_pos (by rw [h27]; rfl)] at H
    exact ⟨w, 1, 1, by simp, H.run, fun q _ => H.regs q (by simp), fun a ha hn => (m _).trans (fr a ha hn),
      .inl ⟨by simp [pairsP], H.pc⟩⟩
  | x :: L, v, hpc, h27, ch, hL, kr, fr => by
    have hM : MEMORY_BYTES = 2 ^ 24 := rfl
    have E := I.env
    have nd2 : (s54T nds).Nd 2 := ⟨le_rfl, by change 2 < 2 * 412; decide⟩
    have nd3 : (s54T nds).Nd 3 := ⟨by decide, by change 3 < 2 * 412; decide⟩
    have rm2 := (s54_room_le nds nd2).1
    have rm3 := (s54_room_le nds nd3).1
    obtain ⟨-, e28, e2lo, e2hi⟩ := s54_eb_ok nds nd2
    obtain ⟨u3eq, u38, u3lo, u3hi⟩ := s54_ub_ok nds nd3
    obtain ⟨-, md3, -⟩ := s54_mod_ok nds nd3
    have hx : x < l.es.length := hL x (List.mem_cons_self ..)
    have l2 := I.l2
    have r3 := I.l3
    -- memory of `v` away from the two written words
    have mv : ∀ a, a < 2 ^ 64 → ¬ RtW a → gw v a = gw s a := fr
    have rw0 : ∀ k, k < 8 → v.getMem (BitVec.ofNat 64 (KG_SP69 + 64 + 8 * k)) = s54W 1 k := fun k hk => by
      refine (mv _ (by unfold KG_SP69; omega) (by unfold RtW KG_SP69; omega)).trans ?_
      exact rowW54 E (i := 2) (by decide) (by decide) hk
    have k8 : v.getReg .x8 = 1#64 := (kr _ (by decide)).trans I.r8
    have k9 : v.getReg .x9 = BitVec.ofNat 64 KG_SP69 := (kr _ (by decide)).trans I.r9
    have k18 : v.getReg .x18 = 24#64 := (kr _ (by decide)).trans E.s2
    have k19 : v.getReg .x19 = 0x50000#64 := (kr _ (by decide)).trans E.s3
    have a9 : ∀ k, v.getReg .x9 + BitVec.ofNat 64 (64 + 8 * k) = BitVec.ofNat 64 (KG_SP69 + 64 + 8 * k) := fun k => by
      rw [k9, add_nat]; congr 1; omega
    -- ms 260, 261
    obtain ⟨v1, H1, m1⟩ := rS3 v hpc
    rw [if_neg (by
      rw [h27, show hd1 (x :: L) = x + 1 from rfl]; intro h
      have := congrArg BitVec.toNat h; rw [tnat (by omega)] at this; simp at this)] at H1
    obtain ⟨v2, H2, e10, m2⟩ := rS4 v1 H1.pc
    rw [H1.regs .x27 (by simp), h27, show hd1 (x :: L) = x + 1 from rfl, sub1 x (by omega)] at e10
    -- the entry
    have g2 : ∀ q ∉ [Reg.x10], v2.getReg q = v.getReg q := fun q hq => (H2.regs q hq).trans (H1.regs q (by simp))
    obtain ⟨v3, R3, p3, e10', g3, m3⟩ := callKids v2 H2.pc ((g2 _ (by decide)).trans k18)
      (by rw [g2 _ (by decide), show (64#64 : Word) = BitVec.ofNat 64 (64 + 8 * 0) from rfl, a9]
          exact ok_hi (by unfold KG_SP69; omega) (by unfold KG_SP69 VM_HI; omega) (by unfold KG_SP69; omega))
      (by rw [g2 _ (by decide), show (72#64 : Word) = BitVec.ofNat 64 (64 + 8 * 1) from rfl, a9]
          exact ok_hi (by unfold KG_SP69; omega) (by unfold KG_SP69 VM_HI; omega) (by unfold KG_SP69; omega))
    have mm2 : ∀ a, v2.getMem a = v.getMem a := fun a => (m2 a).trans (m1 a)
    have eb2 : v3.getReg .x10 = BitVec.ofNat 64 ((s54T nds).eb 2 + 24 * x) := by
      rw [e10', g2 _ (by decide), g2 _ (by decide), k8, e10, mm2, mm2,
        show (72#64 : Word) = BitVec.ofNat 64 (64 + 8 * 1) from rfl, show (64#64 : Word) = BitVec.ofNat 64 (64 + 8 * 0) from rfl,
        a9, a9]
      have e := ebT (nds := nds) E.tab nd2
      rw [show (s54T nds).row 2 = KG_SP69 + 64 + 8 * 0 from rfl, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, add_nat,
        show KG_SP69 + 64 + 8 * 0 + 8 = KG_SP69 + 64 + 8 * 1 from rfl] at e
      have q1 : v.getMem (BitVec.ofNat 64 (KG_SP69 + 64 + 8 * 1)) = s.getMem (BitVec.ofNat 64 (KG_SP69 + 64 + 8 * 1)) :=
        mv _ (by unfold KG_SP69; omega) (by unfold RtW KG_SP69; omega)
      have q0 : v.getMem (BitVec.ofNat 64 (KG_SP69 + 64 + 8 * 0)) = s.getMem (BitVec.ofNat 64 (KG_SP69 + 64 + 8 * 0)) :=
        mv _ (by unfold KG_SP69; omega) (by unfold RtW KG_SP69; omega)
      rw [← q1, ← q0] at e
      rw [show (1#64 : Word) <<< 1 = BitVec.ofNat 64 2 by decide, BitVec.mul_comm, e, mul24]
    have g3' : ∀ q ∉ rtCl, v3.getReg q = v.getReg q := fun q hq => by
      have sK : ∀ q ∈ [Reg.x1, .x6, .x10, .x11, .x28, .x29], q ∈ rtCl := by decide
      have sA : ∀ q ∈ [Reg.x10], q ∈ rtCl := by decide
      rw [g3 q (fun h => hq (sK q h)), g2 q (fun h => hq (sA q h))]
    have mm3 : ∀ a, v3.getMem a = v.getMem a := fun a => (m3 a).trans (mm2 a)
    have ex := I.e2 x hx
    obtain ⟨⟨ev0, ev1, evh⟩, -, -, -⟩ := ex
    -- residue
    obtain ⟨v4, H4, h28, e30, m4⟩ := rS5 v3 p3
      (by rw [eb2]; exact okW (by omega) (by unfold VM_LO; unfold S54_ENT_HI at e2hi; omega))
      (by rw [g3' _ (by decide), show (88#64 : Word) = BitVec.ofNat 64 (64 + 8 * 3) from rfl, a9]
          exact ok_hi (by unfold KG_SP69; omega) (by unfold KG_SP69 VM_HI; omega) (by unfold KG_SP69; omega))
    set res := (l.at' x).toNat % 524288 with hres
    have e30' : v4.getReg .x30 = BitVec.ofNat 64 (8 * res) := by
      rw [e30, eb2, g3' _ (by decide), show (88#64 : Word) = BitVec.ofNat 64 (64 + 8 * 3) from rfl, a9, mm3, mm3]
      rw [show v.getMem (BitVec.ofNat 64 (KG_SP69 + 64 + 8 * 3)) = s54W 1 3 from rw0 3 (by decide), w13]
      rw [show v.getMem (BitVec.ofNat 64 ((s54T nds).eb 2 + 24 * x)) = s.getMem (BitVec.ofNat 64 ((s54T nds).eb 2 + 24 * x)) from
        mv _ (by unfold S54_ENT_HI at e2hi; omega) (by unfold RtW; omega), ev0]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, lo_mod, tnat (by omega), Nat.shiftLeft_eq]
      have : res < 524288 := Nat.mod_lt _ (by decide)
      rw [hres]; unfold PSt.at'; omega
    have rl : res < 524288 := Nat.mod_lt _ (by decide)
    -- bucket head of node 3
    have sB : ∀ q ∈ [Reg.x28, .x30, .x31], q ∈ rtCl := by decide
    have g4 : ∀ q ∉ rtCl, v4.getReg q = v.getReg q := fun q hq => (H4.regs q (fun h => hq (sB q h))).trans (g3' q hq)
    obtain ⟨v5, R5, p5, e5, g5, m5⟩ := callHead (k := 269) (w := 0x1ac000ef#32) (off := 0x1ac#21) (by decide) (by decide) rfl
      (by decide) v4 H4.pc
      (by rw [g4 _ (by decide), show (104#64 : Word) = BitVec.ofNat 64 (64 + 8 * 5) from rfl, a9]
          exact ok_hi (by unfold KG_SP69; omega) (by unfold KG_SP69 VM_HI; omega) (by unfold KG_SP69; omega))
      (by rw [g4 _ (by decide), show (120#64 : Word) = BitVec.ofNat 64 (64 + 8 * 7) from rfl, a9]
          exact ok_hi (by unfold KG_SP69; omega) (by unfold KG_SP69 VM_HI; omega) (by unfold KG_SP69; omega))
    have mm4 : ∀ a, v4.getMem a = v.getMem a := fun a => (m4 a).trans (mm3 a)
    have ub3 : v5.getReg .x5 = BitVec.ofNat 64 ((s54T nds).ub 3) := by
      rw [e5, h28, g4 _ (by decide), show (104#64 : Word) = BitVec.ofNat 64 (64 + 8 * 5) from rfl,
        show (120#64 : Word) = BitVec.ofNat 64 (64 + 8 * 7) from rfl, a9, a9, mm4, mm4, rw0 5 (by decide), rw0 7 (by decide)]
      rw [← u3eq, ← s54T_w01 nds 1 7 (by decide)]
      congr 1
    have sH : ∀ q ∈ [Reg.x1, .x5, .x6, .x7], q ∈ rtCl := by decide
    have x30 : v5.getReg .x30 = BitVec.ofNat 64 (8 * res) := (g5 .x30 (by decide)).trans e30'
    have x10 : v5.getReg .x10 = BitVec.ofNat 64 ((s54T nds).eb 2 + 24 * x) :=
      (g5 .x10 (by decide)).trans ((H4.regs .x10 (by decide)).trans eb2)
    have G5 : ∀ q ∉ rtCl, v5.getReg q = v.getReg q := fun q hq => (g5 q (fun h => hq (sH q h))).trans (g4 q hq)
    have mm5 : ∀ a, v5.getMem a = v.getMem a := fun a => (m5 a).trans (mm4 a)
    have x27 : v5.getReg .x27 = BitVec.ofNat 64 (x + 1) := by
      rw [g5 .x27 (by decide), H4.regs .x27 (by decide), g3 .x27 (by decide), H2.regs .x27 (by decide),
        H1.regs .x27 (by simp), h27]; rfl
    have x19 : v5.getReg .x19 = 0x50000#64 := (G5 _ (by decide)).trans k19
    have hbt : (s54T nds).bt 3 = 524288 := mod3
    have md3' : res < s54Alloc 3 := by rw [mod3] at md3; omega
    have u3hi' := u3hi
    have hres8 : ((s54T nds).ub 3 + 8 * res) < S54_TAB_HI := by omega
    set R' := inResidue ((s54T nds).bt 3) r.es ur res with hR'
    have bk := I.u3 res (by rw [hbt]; exact rl)
    rw [← hR'] at bk
    have hR : ∀ y ∈ R', y < r.es.length := fun y hy => I.ur y (List.mem_of_mem_filter hy)
    have h1R := hd1_lt hR
    have h1R' := hd1_rev_lt hR
    have a530 : v5.getReg .x5 + v5.getReg .x30 = BitVec.ofNat 64 ((s54T nds).ub 3 + 8 * res) := by
      rw [ub3, x30, add_nat]
    have lw5 : (UnOp.ld LoadKind.wu 0).eval (v5.getMem (v5.getReg .x5 + v5.getReg .x30)) = BitVec.ofNat 64 (hd1 R') := by
      rw [a530, mm5, show v.getMem (BitVec.ofNat 64 ((s54T nds).ub 3 + 8 * res)) = s.getMem (BitVec.ofNat 64 ((s54T nds).ub 3 + 8 * res))
        from mv _ (by unfold S54_TAB_HI at hres8; omega) (by unfold RtW; unfold S54_TAB_LO at u3lo; omega), bk.1]
      exact wu_lo (by omega) (by omega)
    have lh5 : (UnOp.ld LoadKind.hu 6).eval (v5.getMem (v5.getReg .x10 + 16#64)) = BitVec.ofNat 64 (hd1 L) := by
      apply BitVec.eq_of_toNat_eq
      rw [hu_fld, x10, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, add_nat, mm5,
        show v.getMem (BitVec.ofNat 64 ((s54T nds).eb 2 + 24 * x + 16)) = s.getMem (BitVec.ofNat 64 ((s54T nds).eb 2 + 24 * x + 16))
        from mv _ (by unfold S54_ENT_HI at e2hi; omega) (by unfold RtW; omega)]
      have c1 := ch.1
      unfold fld Sr.lw at c1
      rw [c1, tnat (by have := hd1_lt (fun j hj => hL j (List.mem_cons_of_mem _ hj)); omega)]
    have a16 : v5.getReg .x10 + 16#64 = BitVec.ofNat 64 ((s54T nds).eb 2 + 24 * x + 16) := by
      rw [x10, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, add_nat]
    have a88 : v5.getReg .x19 + 88#64 = BitVec.ofNat 64 0x50058 := by rw [x19]; rfl
    have a120 : v5.getReg .x19 + 120#64 = BitVec.ofNat 64 0x50078 := by rw [x19]; rfl
    obtain ⟨v6, H6, e27', m6⟩ := rS6 v5 p5
      (by rw [a16, a120, Ne, ofNat_inj (by unfold S54_ENT_HI at e2hi; omega) (by decide)]; omega)
      (by rw [a16, a88, Ne, ofNat_inj (by unfold S54_ENT_HI at e2hi; omega) (by decide)]; omega)
      (by rw [x10, tnat (by unfold S54_ENT_HI at e2hi; omega)]; omega)
      (by rw [x10, show (22#64 : Word) = BitVec.ofNat 64 22 from rfl, add_nat]
          exact ok_sub_lo (by omega) (by unfold VM_LO; unfold S54_ENT_HI at e2hi; omega))
      (by rw [a88]; exact okW (by decide) (by decide))
      (by rw [a120]; exact okW (by decide) (by decide))
      (by rw [a530, tnat (by unfold S54_TAB_HI at hres8; omega)]; omega)
      (by rw [a530]; exact ok_sub_lo (by omega) (by unfold VM_LO; unfold S54_TAB_HI at hres8 u3hi'; omega))
    rw [lw5, lh5, x27, a88, a120, sub1 x (by omega)] at *
    have G6 : ∀ q ∉ rtCl, v6.getReg q = v.getReg q := fun q hq => (H6.regs q (fun h => hq (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> decide))).trans (G5 q hq)
    have fr6 : Fr RtW s v6 := fun a ha hn => by
      have hn' : ¬ (a = 0x50058 ∨ a = 0x50078) := hn
      rw [show gw v6 a = v6.getMem (BitVec.ofNat 64 a) from rfl, m6, if_neg (by rw [ofNat_inj ha (by decide)]; omega),
        if_neg (by rw [ofNat_inj ha (by decide)]; omega), mm5]
      exact mv a ha hn
    have pc : pairsP 524288 l r (x :: L) ur = R'.map (fun y => (x, y)) ++ pairsP 524288 l r L ur := by
      rw [pairs_cons, filt_res, hR', hbt]
    have steps1 : SafeSteps s54KgImage v _ _ v6 :=
      ((((H1.run.trans H2.run).trans R3).trans H4.run).trans R5).trans H6.run
    by_cases hz : hd1 R' = 0
    · rw [if_pos (by rw [hz])] at H6
      have hR0 : R' = [] := by
        cases hh : R' with
        | nil => rfl
        | cons y ys => rw [hh] at hz; simp [hd1] at hz
      obtain ⟨w, ns, cs, hn, R, G, frw, res'⟩ := rootL I L v6 H6.pc e27' ch.2
        (fun j hj => hL j (List.mem_cons_of_mem _ hj)) (fun q hq => (G6 q hq).trans (kr q hq)) fr6
      refine ⟨w, 1 + 1 + 12 + 6 + 6 + 8 + ns, _, by simp only [List.length_cons]; omega, steps1.trans R,
        fun q hq => (G q hq).trans (G6 q hq), frw, ?_⟩
      rw [pc, hR0, List.map_nil, List.nil_append]
      exact res'
    · rw [if_neg (by
        intro h; have := congrArg BitVec.toNat h; rw [tnat (by omega)] at this; exact hz this)] at H6
      obtain ⟨y, ys, hy⟩ : ∃ y ys, R' = y :: ys := by
        cases hh : R' with
        | nil => rw [hh] at hz; exact absurd rfl hz
        | cons y ys => exact ⟨y, ys, rfl⟩
      obtain ⟨w, Rw, pw, rw', mw⟩ := s54_jmp_safe (off := 0x1ffc74#21) (tgt := ad MB 51) (msub 278 1) rfl (by decide) v6 H6.pc
      refine ⟨w, 1 + 1 + 12 + 6 + 6 + 8 + 1, _, by simp only [List.length_cons]; omega, steps1.trans Rw,
        fun q hq => (rw' q).trans (G6 q hq), fun a ha hn => (mw _).trans (fr6 a ha hn), .inr ⟨x, y, _, by rw [pc, hy]; rfl, pw, ?_, ?_⟩⟩
      · show w.getMem _ = _
        rw [mw, m6, if_pos rfl]
      · show w.getMem _ = _
        rw [mw, m6, if_neg (by decide), if_pos rfl, hy]
        exact sub1 y (by have := hR y (by rw [hy]; exact List.mem_cons_self ..); omega)

/-- **Root scan**, ms 257 to the pick (ms 51) or the finish. -/
theorem rootS {nds : List (List Node)} {l r : PSt} {ul ur : List Nat} {s : MachineState} (I : RootIn nds l r ul ur s)
    (hpc : s.pc = ad MB 257) :
    ∃ w ns cs, ns ≤ 34 * ul.length + 10 ∧ SafeSteps s54KgImage s ns cs w ∧ RegsPreserved rtCl s w ∧ Fr RtW s w ∧
      ((pairsP 524288 l r ul ur = [] ∧ w.pc = S54_PC_kg_finish) ∨
       (∃ x y P, pairsP 524288 l r ul ur = (x, y) :: P ∧ w.pc = ad MB 51 ∧
          gw w 0x50058 = BitVec.ofNat 64 x ∧ gw w 0x50078 = BitVec.ofNat 64 y)) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have E := I.env
  have nd2 : (s54T nds).Nd 2 := ⟨le_rfl, by change 2 < 2 * 412; decide⟩
  have rm2 := (s54_room_le nds nd2).1
  obtain ⟨u2eq, u28, u2lo, u2hi⟩ := s54_ub_ok nds nd2
  obtain ⟨-, md2, -⟩ := s54_mod_ok nds nd2
  have k9 := I.r9
  have a9 : ∀ k, s.getReg .x9 + BitVec.ofNat 64 (64 + 8 * k) = BitVec.ofNat 64 (KG_SP69 + 64 + 8 * k) := fun k => by
    rw [k9, add_nat]; congr 1; omega
  have rw0 : ∀ k, k < 8 → s.getMem (BitVec.ofNat 64 (KG_SP69 + 64 + 8 * k)) = s54W 1 k := fun k hk =>
    rowW54 E (i := 2) (k := k) (by decide) (by decide) hk
  obtain ⟨v1, H1, e28, m1⟩ := rS1 s hpc
  obtain ⟨v2, R2, p2, e5, g2, m2⟩ := callHead (k := 258) (w := 0x1d8000ef#32) (off := 0x1d8#21) (by decide) (by decide) rfl
    (by decide) v1 H1.pc
    (by rw [H1.regs .x9 (by decide), show (104#64 : Word) = BitVec.ofNat 64 (64 + 8 * 5) from rfl, a9]
        exact ok_hi (by unfold KG_SP69; omega) (by unfold KG_SP69 VM_HI; omega) (by unfold KG_SP69; omega))
    (by rw [H1.regs .x9 (by decide), show (120#64 : Word) = BitVec.ofNat 64 (64 + 8 * 7) from rfl, a9]
        exact ok_hi (by unfold KG_SP69; omega) (by unfold KG_SP69 VM_HI; omega) (by unfold KG_SP69; omega))
  have mm : ∀ a, v2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have ub2 : v2.getReg .x5 = BitVec.ofNat 64 ((s54T nds).ub 2) := by
    rw [e5, e28, H1.regs .x9 (by decide), show (104#64 : Word) = BitVec.ofNat 64 (64 + 8 * 5) from rfl,
      show (120#64 : Word) = BitVec.ofNat 64 (64 + 8 * 7) from rfl, a9, a9, m1, m1, rw0 5 (by decide), rw0 7 (by decide)]
    rw [← u2eq, ← s54T_w01 nds 1 7 (by decide)]
    congr 1
  have hU : ∀ j ∈ ul, j < (s54T nds).room 2 := fun j hj => by have := I.ul j hj; have := I.l2; omega
  obtain ⟨v3, H3, e27, m3⟩ := rS2 v2 p2 (by rw [ub2, tnat (by unfold S54_TAB_HI at u2hi; omega)]; exact u28)
    (by rw [ub2]; have := (s54_mod_ok nds nd2).1; exact ok_sub_lo (by omega) (by unfold VM_LO; unfold S54_TAB_HI at u2hi; omega))
  rw [ub2, mm, I.u2.1, wu_lo (by have := hd1_lt hU; omega) (by have := hd1_rev_lt hU; omega)] at e27
  have G3 : ∀ q ∉ rtCl, v3.getReg q = s.getReg q := fun q hq => by
    rw [H3.regs q (fun h => hq (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; decide)),
      g2 q (fun h => hq (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> decide)),
      H1.regs q (fun h => hq (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; decide))]
  obtain ⟨w, ns, cs, hn, R, G, frw, res⟩ := rootL I ul v3 H3.pc e27 I.u2.2 I.ul G3
    (Fr.of_eq fun a => (m3 a).trans (mm a))
  exact ⟨w, 1 + 6 + 1 + ns, _, by omega, ((H1.run.trans R2).trans H3.run).trans R, fun q hq => (G q hq).trans (G3 q hq), frw, res⟩


/-! ### Helpers of the second phase -/

theorem pick_val (st : PSt) (j : Nat) : (st.pick j).val = (st.es.getD j default).v := by
  cases st <;> rfl

theorem sub_ne {j : Nat} (h2 : Sub 2 j) (h3 : Sub 3 j) : False := by
  obtain ⟨a, ha⟩ := h2
  obtain ⟨b, hb⟩ := h3
  have p1 : 2 * 2 ^ a ≤ j := by
    have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos a)).1 (by omega : 2 ≤ j / 2 ^ a); omega
  have p2 : j < 3 * 2 ^ a := by
    have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos a)).1 (by omega : j / 2 ^ a < 3); omega
  have q1 : 3 * 2 ^ b ≤ j := by
    have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos b)).1 (by omega : 3 ≤ j / 2 ^ b); omega
  have q2 : j < 4 * 2 ^ b := by
    have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).1 (by omega : j / 2 ^ b < 4); omega
  rcases Nat.lt_or_ge a b with h | h
  · have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h
    rw [Nat.pow_succ] at this; omega
  · rcases Nat.eq_or_lt_of_le h with rfl | h
    · omega
    · have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) h
      rw [Nat.pow_succ] at this; omega

theorem own_nowork {nds : List (List Node)} {j a : Nat} (hj : j < 824) (h : S54Own (s54T nds) j a) :
    ¬ (0x118000 ≤ a ∧ a < 0x190000 ∨ 0x58c000 ≤ a ∧ a < 0x5b8000) := by
  rcases h with h | ⟨nd, h1 | h1 | h1⟩
  · simp only [Tab.sa] at h; omega
  · have := s54_eb_ok nds nd; simp only [S54_ENT_HI] at *; omega
  · have := s54_lb_ok nds nd; simp only [S54_TAB_LO, S54_TAB_HI] at *; omega
  · have := s54_ub_ok nds nd; simp only [S54_TAB_LO, S54_TAB_HI] at *; omega

theorem chgB_keep {nds : List (List Node)} {i : Nat} {s u : MachineState} (h : S54ChgN (s54T nds) (Sub i) s u) {j a : Nat}
    (j1 : 1 ≤ j) (j2 : j < 824) (hn : ¬ Sub i j) (ha : S54Own (s54T nds) j a) : gw u a = gw s a := by
  obtain ⟨n1, n2⟩ := s54Own_scr nds j2 ha
  exact h a n2 n1 (own_nowork j2 ha) (s54_own_wrk nds j2 ha).2 fun j' h1 h2 hs ho => hn (by
    rw [s54T_sep nds j j' a j1 j2 h1 (by change j' < 2 * 412 at h2; omega) ha ho]; exact hs)

theorem chg_keep {nds : List (List Node)} {s u : MachineState} (h : S54ChgL (s54T nds) (Sub 1) s u) {a : Nat}
    (ha : a < 2 ^ 24) (hs : ¬ Scr (s54T nds) a) (hnn : ¬ (0x70000 ≤ a ∧ a < 0x7ce00 ∧ a % 128 < 8))
    (hn : ∀ j, j < 824 → ¬ S54Own (s54T nds) j a) : gw u a = gw s a :=
  h a ha hs hnn fun j _ h2 _ => hn j (by change j < 2 * 412 at h2; omega)

/-- `S54LazyAt` of a subtree survives a change of nodes outside it. -/
theorem lazy_chgB {nds : List (List Node)} {c : Ctx} {i i' : Nat} {s u : MachineState} (h : S54ChgN (s54T nds) (Sub i) s u)
    {t : Tr} {k x rd : Nat} {st : PSt} (f : Fits (s54T nds) c t i' k x) (i2 : 2 ≤ i') (hd : ∀ j, Sub i' j → ¬ Sub i j)
    (la : S54LazyAt (s54T nds) s t i' rd st) : S54LazyAt (s54T nds) u t i' rd st := by
  refine S54LazyAt.mark (by omega) (fun _ _ => i2) la fun j es hj => ?_
  obtain ⟨j1, j2, sj⟩ := S54AtE.nd f la hj
  change j < 2 * 412 at j2
  have kp : ∀ a, S54Own (s54T nds) j a → gw u a = gw s a := fun a ha => chgB_keep h (by omega) (by omega) (hd j sj) ha
  refine ⟨fun z hz => kp _ (.inl ⟨by omega, by omega⟩), fun hj2 => ?_⟩
  have ndj : (s54T nds).Nd j := ⟨hj2, j2⟩
  obtain ⟨rd', N⟩ := S54LazyAt.node (by omega) la hj hj2
  have rm := N.room
  obtain ⟨-, mo1, mo2, -⟩ := s54_mod_ok nds ndj
  have hbt : (s54T nds).bt j = s54Mod j := rfl
  exact ⟨fun y hy => ⟨kp _ (.inr ⟨ndj, .inl ⟨by omega, by omega⟩⟩), kp _ (.inr ⟨ndj, .inl ⟨by omega, by omega⟩⟩),
    .inl (kp _ (.inr ⟨ndj, .inl ⟨by omega, by omega⟩⟩))⟩,
    fun y hy => kp _ (.inr ⟨ndj, .inr (.inl ⟨by omega, by omega⟩)⟩)⟩

theorem entT_top {nds : List (List Node)} {s : MachineState} {i : Nat} (hi : 2 ≤ i) {st : PSt} (h : EntT (s54T nds) s i st) :
    EntsAt s ((s54T nds).eb i) st.es ∧ st.es.length ≤ (s54T nds).room i := by
  cases st with
  | tip es => exact h
  | join es l r _ _ => exact h.1 (by omega)

/-- Entries of node `j` survive a change of nodes `S`. -/
theorem ents_chgB {nds : List (List Node)} {i j : Nat} {s u : MachineState} (h : S54ChgN (s54T nds) (Sub i) s u)
    (j2 : 2 ≤ j) (j3 : j < 824) (hn : ¬ Sub i j) {es : List PEnt} (he : EntsAt s ((s54T nds).eb j) es)
    (hl : es.length ≤ (s54T nds).room j) : EntsAt u ((s54T nds).eb j) es := fun y hy => by
  have ndj : (s54T nds).Nd j := ⟨j2, by change j < 2 * 412; omega⟩
  have kp : ∀ z < 24, gw u ((s54T nds).eb j + 24 * y + z) = gw s ((s54T nds).eb j + 24 * y + z) := fun z hz =>
    chgB_keep h (by omega) j3 hn (.inr ⟨ndj, .inl ⟨by omega, by omega⟩⟩)
  have e := he y hy
  unfold EntAt Val Sr.lw at e ⊢
  have k0 := kp 0 (by decide); have k8 := kp 8 (by decide); have k16 := kp 16 (by decide)
  simp only [Nat.add_zero] at k0
  simp only [gw] at k0 k8 k16
  rw [k0, k8, k16]; exact e

theorem chain_keep {f : Nat} {s u : MachineState} {eb : Nat} :
    ∀ {L : List Nat}, (∀ j ∈ L, gw u (eb + 24 * j + 16) = gw s (eb + 24 * j + 16)) → Chain f s eb L → Chain f u eb L
  | [], _, _ => trivial
  | j :: L, h, ⟨c1, c2⟩ => ⟨by unfold fld Sr.lw at c1 ⊢; rw [show u.getMem _ = s.getMem _ from h j (List.mem_cons_self ..)]; exact c1,
      chain_keep (fun j' hj => h j' (List.mem_cons_of_mem _ hj)) c2⟩

theorem bkt2_chgB {nds : List (List Node)} {s u : MachineState} (h : S54ChgN (s54T nds) (Sub 3) s u) {us : List Nat}
    (hb : Bkt 48 s ((s54T nds).ub 2) ((s54T nds).eb 2) us) (hl : ∀ j ∈ us, j < (s54T nds).room 2) :
    Bkt 48 u ((s54T nds).ub 2) ((s54T nds).eb 2) us := by
  have nd2 : (s54T nds).Nd 2 := ⟨le_rfl, by change 2 < 2 * 412; decide⟩
  have n23 : ¬ Sub 3 2 := fun h => sub_ne (Sub.reflZ 2) h
  obtain ⟨mo1, mo2, -⟩ := s54_mod_ok nds nd2
  refine ⟨?_, chain_keep (fun j hj => chgB_keep h (by decide) (by decide) n23
    (.inr ⟨nd2, .inl ⟨by omega, by have := hl j hj; omega⟩⟩)) hb.2⟩
  exact (show u.getMem _ = s.getMem _ from chgB_keep h (by decide) (by decide) n23
    (.inr ⟨nd2, .inr (.inr ⟨le_rfl, by omega⟩)⟩)).trans hb.1

/-- The contract's post-condition, without the block count. -/
def Post (t : MachineState) (top : Option (VT × VT)) : Prop :=
  t.pc = S54_PC_kg_finish ∧ t.getReg .x3 = 0x1000#64 ∧
  t.getReg .x19 = 0x50000#64 ∧ t.getReg .x21 = 5#64 ∧
  t.getMem 0x1008#64 = 0#64 ∧ t.getMem 0x1030#64 = 0#64 ∧ t.getMem 0x1038#64 = 0#64 ∧
  t.getMem 0x50040#64 = nodeLo0 ((top.map nodesOf).getD (0, 0)).1 ∧
  t.getMem 0x50048#64 = nodeLo1 ((top.map nodesOf).getD (0, 0)).1 ∧
  t.getMem 0x50060#64 = nodeLo0 ((top.map nodesOf).getD (0, 0)).2 ∧
  t.getMem 0x50068#64 = nodeLo1 ((top.map nodesOf).getD (0, 0)).2 ∧
  nodeHiBit ((top.map nodesOf).getD (0, 0)).1 = 0 ∧
  nodeHiBit ((top.map nodesOf).getD (0, 0)).2 = 0

/-- The four result words are zero. -/
def Z4 (s : MachineState) : Prop := gw s 0x50040 = 0#64 ∧ gw s 0x50048 = 0#64 ∧ gw s 0x50060 = 0#64 ∧ gw s 0x50068 = 0#64

theorem Z4.fr {A : Nat → Prop} {s u : MachineState} (z : Z4 s) (fr : Fr A s u)
    (hA : ∀ a, A a → a ≠ 0x50040 ∧ a ≠ 0x50048 ∧ a ≠ 0x50060 ∧ a ≠ 0x50068) : Z4 u :=
  ⟨(fr _ (by decide) fun h => (hA _ h).1 rfl).trans z.1, (fr _ (by decide) fun h => (hA _ h).2.1 rfl).trans z.2.1,
   (fr _ (by decide) fun h => (hA _ h).2.2.1 rfl).trans z.2.2.1, (fr _ (by decide) fun h => (hA _ h).2.2.2 rfl).trans z.2.2.2⟩

/-- From the pick (ms 51) to the finish. -/
theorem pickP {nds : List (List Node)} {l r : PSt} {x1 x2 : Nat} {s : MachineState} (E : SEnv nds s) (hpc : s.pc = ad MB 51)
    (e2 : EntsAt s ((s54T nds).eb 2) l.es) (e3 : EntsAt s ((s54T nds).eb 3) r.es)
    (h1 : x1 < l.es.length) (h2 : x2 < r.es.length) (l2 : l.es.length ≤ (s54T nds).room 2) (l3 : r.es.length ≤ (s54T nds).room 3)
    (s2 : gw s 0x50058 = BitVec.ofNat 64 x1) (s3 : gw s 0x50078 = BitVec.ofNat 64 x2) :
    ∃ t n c, n ≤ 25000 ∧ SafeSteps s54KgImage s n c t ∧ Post t (some (l.pick x1, r.pick x2)) := by
  have P : PK0 nds x1 x2 (l.es.getD x1 default) (r.es.getD x2 default) s :=
    ⟨E.s3, E.s4, E.s2, E.tab, e2 x1 h1, e3 x2 h2, by omega, by omega⟩
  obtain ⟨t, n, c, hn, R, pc, g, m, a1, a2, a3, a4⟩ := pickS P hpc E.sp s2 s3
  have k : ∀ a, a < 0x50040 → gw t a = gw s a := fun a ha => m a (by omega) (.inl ha)
  refine ⟨t, n, c, hn, R, pc, (g _ (by decide)).trans E.gp, (g _ (by decide)).trans E.s3, (g _ (by decide)).trans E.s5,
    (k 0x1008 (by decide)).trans E.z8, (k 0x1030 (by decide)).trans E.z48, (k 0x1038 (by decide)).trans E.z56, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Option.map_some, Option.getD_some, nodesOf, pick_val]; exact a1
  · simp only [Option.map_some, Option.getD_some, nodesOf, pick_val]; exact a2
  · simp only [Option.map_some, Option.getD_some, nodesOf, pick_val]; exact a3
  · simp only [Option.map_some, Option.getD_some, nodesOf, pick_val]; exact a4
  · simp only [Option.map_some, Option.getD_some, nodesOf, pick_val]; exact (e2 x1 h1).1.2.2
  · simp only [Option.map_some, Option.getD_some, nodesOf, pick_val]; exact (e3 x2 h2).1.2.2

/-- Memory of the nodes is the same. -/
def HiEq (s u : MachineState) : Prop := ∀ a, 0x110000 ≤ a → a < S54_TAB_HI → gw u a = gw s a

theorem HiEq.of_eq {s u : MachineState} (h : ∀ a, u.getMem a = s.getMem a) : HiEq s u := fun _ _ _ => h _

theorem HiEq.of_fr {A : Nat → Prop} {s u : MachineState} (h : Fr A s u) (hA : ∀ a, A a → a < 0x110000) : HiEq s u :=
  fun a h1 h2 => h a (by unfold S54_TAB_HI at h2; omega) fun x => by have := hA a x; omega

theorem HiEq.trans {s t u : MachineState} (h : HiEq s t) (h' : HiEq t u) : HiEq s u := fun a h1 h2 => (h' a h1 h2).trans (h a h1 h2)

theorem ents_hi {nds : List (List Node)} {s u : MachineState} (h : HiEq s u) {j : Nat} (nd : (s54T nds).Nd j)
    {es : List PEnt} (he : EntsAt s ((s54T nds).eb j) es) (hl : es.length ≤ (s54T nds).room j) :
    EntsAt u ((s54T nds).eb j) es := fun y hy => by
  obtain ⟨-, -, e1, e2⟩ := s54_eb_ok nds nd
  have kp : ∀ z < 24, gw u ((s54T nds).eb j + 24 * y + z) = gw s ((s54T nds).eb j + 24 * y + z) := fun z hz =>
    h _ (by omega) (by unfold S54_ENT_HI at e2; unfold S54_TAB_HI; omega)
  have e := he y hy
  unfold EntAt Val Sr.lw at e ⊢
  have k0 := kp 0 (by decide); have k8 := kp 8 (by decide); have k16 := kp 16 (by decide)
  simp only [Nat.add_zero] at k0
  simp only [gw] at k0 k8 k16
  rw [k0, k8, k16]; exact e

theorem rootIn_hi {nds : List (List Node)} {l r : PSt} {ul ur : List Nat} {s u : MachineState} (I : RootIn nds l r ul ur s)
    (E : SEnv nds u) (r8 : u.getReg .x8 = 1#64) (r9 : u.getReg .x9 = BitVec.ofNat 64 KG_SP69) (h : HiEq s u) :
    RootIn nds l r ul ur u := by
  have nd2 : (s54T nds).Nd 2 := ⟨le_rfl, by change 2 < 2 * 412; decide⟩
  have nd3 : (s54T nds).Nd 3 := ⟨by decide, by change 3 < 2 * 412; decide⟩
  have l2 := I.l2; have l3 := I.l3
  obtain ⟨-, -, e1, e2⟩ := s54_eb_ok nds nd3
  obtain ⟨-, -, e1', e2'⟩ := s54_eb_ok nds nd2
  obtain ⟨-, -, u1, u2⟩ := s54_ub_ok nds nd3
  obtain ⟨-, -, u1', u2'⟩ := s54_ub_ok nds nd2
  obtain ⟨-, mo, -⟩ := s54_mod_ok nds nd3
  have hbt : (s54T nds).bt 3 = s54Mod 3 := rfl
  refine ⟨E, r8, r9, ents_hi h nd2 I.e2 I.l2, ents_hi h nd3 I.e3 I.l3, I.l2, I.l3, ⟨?_, chain_keep (fun j hj => ?_) I.u2.2⟩,
    S54Bkts.frameZ (n := r.es.length) (fun j hj => h _ (by omega) (by unfold S54_ENT_HI at e2; unfold S54_TAB_HI; omega))
      (fun x hx => h _ (by unfold S54_TAB_LO at u1; omega) (by omega)) I.ur I.u3, I.ul, I.ur⟩
  · have mo2 := (s54_mod_ok nds nd2).1
    exact (show u.getMem _ = s.getMem _ from h _ (by unfold S54_TAB_LO at u1'; omega) (by have := (s54_mod_ok nds nd2).2.1; omega)).trans I.u2.1
  · have := I.ul j hj
    exact h _ (by omega) (by unfold S54_ENT_HI at e2'; unfold S54_TAB_HI; omega)

theorem len_le {L : List Nat} {N : Nat} (hd : L.Nodup) (h : ∀ x ∈ L, x < N) : L.length ≤ N := by
  have := (hd.subperm (l₂ := List.range N) fun x hx => List.mem_range.2 (h x hx)).length_le
  simpa using this


/-! ### Second phase: the two batches, the root scan and the pick -/

theorem bkt_mem {f : Nat} {s u : MachineState} (h : ∀ a, u.getMem a = s.getMem a) {a eb : Nat} {L : List Nat}
    (hb : Bkt f s a eb L) : Bkt f u a eb L :=
  ⟨(h _).trans hb.1, chain_keep (fun _ _ => h _) hb.2⟩

theorem bkts_mem {f : Nat} {s u : MachineState} (h : ∀ a, u.getMem a = s.getMem a) {a eb m n : Nat} {es : List PEnt}
    {L : List Nat} (hL : ∀ j ∈ L, j < n) (hb : S54Bkts f s a eb m es L) : S54Bkts f u a eb m es L :=
  S54Bkts.frameZ (fun _ _ => h _) (fun _ _ => h _) hL hb

theorem Z4.out {nds : List (List Node)} {s u : MachineState} (z : Z4 s) (h : MemEqOutside (S54Wr (s54T nds)) s u) : Z4 u := by
  have k : ∀ a, 0x50000 ≤ a → a < 0x70000 → gw u a = gw s a := fun a h1 h2 => h _ fun rng hr => by
    rw [tnat (by omega)]
    simp only [S54Wr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp only [s54T, S54_SP_F, KG_SP69, S54_TAB_HI] <;> omega
  exact ⟨(k _ (by decide) (by decide)).trans z.1, (k _ (by decide) (by decide)).trans z.2.1,
    (k _ (by decide) (by decide)).trans z.2.2.1, (k _ (by decide) (by decide)).trans z.2.2.2⟩

theorem Z4.eq {s u : MachineState} (z : Z4 s) (h : ∀ a, u.getMem a = s.getMem a) : Z4 u :=
  ⟨(h _).trans z.1, (h _).trans z.2.1, (h _).trans z.2.2.1, (h _).trans z.2.2.2⟩

theorem post_none {nds : List (List Node)} {w : MachineState} (E : SEnv nds w) (z : Z4 w) (hpc : w.pc = S54_PC_kg_finish) :
    Post w none := by
  obtain ⟨n0, n1, nh⟩ := node_zero
  refine ⟨hpc, E.gp, E.s3, E.s5, E.z8, E.z48, E.z56, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Option.map_none, Option.getD_none]
  exacts [z.1.trans n0.symm, z.2.1.trans n1.symm, z.2.2.1.trans n0.symm, z.2.2.2.trans n1.symm, nh, nh]

theorem sub64 : BitVec.ofNat 64 (KG_SP69 + 64) + 18446744073709551552#64 = BitVec.ofNat 64 KG_SP69 := by
  apply BitVec.eq_of_toNat_eq
  have : KG_SP69 = 16776496 := rfl
  rw [this]; decide

theorem phase2 {cL : Nat} {W : Tr → Nat → Nat} (hB : S54BatchTop' W cL) {nds : List (List Node)} {c : Ctx} (plain : Signer.Plain c)
    {β n k : Nat} {tl tr : Tr} (f : Fits (s54T nds) c (.join β n tl tr) 1 k 0) {l r : PSt} {st : Nat}
    {q : List (Nat × Nat)} {u : MachineState} (E : SEnv nds u) (hpc : u.pc = ad MB 79)
    (la : S54LazyAt (s54T nds) u (.join β n tl tr) 1 0 (.join [] l r st q))
    (el : l.es.length = (st + 1) / 2) (er : r.es.length = st / 2) (evl : Even tl l) (evr : Even tr r)
    (pdl : Pd tl l) (pdr : Pd tr r) (mz : MarkZ u) (z : Z4 u) :
    AmtS u (do
        let (l', _, ul) ← batchP c tl (k - 1) 0 l
        let (r', _, ur) ← batchP c tr (k - 1) 1 r
        pure ((pairsP β l' r' ul ur).head?.map fun p => (l'.pick p.1, r'.pick p.2)))
      ((W tl 2 - cL * tot l) + (W tr 3 - cL * tot r) + 1000000) fun w y κ m =>
        Post w y ∧ m + tot l + tot r ≤ tl.hardAt + tr.hardAt := by
  have hβ : β = 524288 := by rw [← f.2.2.2.1]; exact mod2
  subst hβ
  have fl : Fits (s54T nds) c tl 2 (k - 1) 0 := f.2.2.2.2.2.1
  have fr' : Fits (s54T nds) c tr 3 (k - 1) 1 := f.2.2.2.2.2.2
  have nd2 : (s54T nds).Nd 2 := ⟨le_rfl, by change 2 < 2 * 412; decide⟩
  have nd3 : (s54T nds).Nd 3 := ⟨by decide, by change 3 < 2 * 412; decide⟩
  have rm2 := (s54_room_le nds nd2).1
  -- to the descent of node 2
  obtain ⟨u1, H1, a8, a9, m1⟩ := gS1 u hpc
  rw [if_neg (by rw [E.s4]; decide)] at H1
  obtain ⟨u2, H2, b8, b9, m2⟩ := gS2 u1 H1.pc
  have mm2 : ∀ a, u2.getMem a = u.getMem a := fun a => (m2 a).trans (m1 a)
  have E2 : SEnv nds u2 := E.keepC (cl := [.x8, .x9]) (H1.regs.trans H2.regs (by simp) (by simp)) (by decide) mm2
  have A2 : AtN (s54T nds) u2 2 := ⟨by rw [b8, a8]; rfl, by rw [b9, a9, E.sp]; rfl⟩
  have la2 : S54LazyAt (s54T nds) u2 tl 2 l.es.length l := by
    have h := la.2.2.2.2.2.1
    rw [show min ((st + 1) / 2) l.es.length = l.es.length by omega] at h
    exact lazy_fr (A := fun _ => False) (Fr.of_eq mm2) (fun _ h => h.elim) fl (by decide) (fun _ _ => le_rfl) h
  have mz2 : MarkZ u2 := fun i hi => (mm2 _).trans (mz i hi)
  refine (AmtS.steps (k1 := 6) (K := (W tl 2 - cL * tot l) + (W tr 3 - cL * tot r) + 999994) (H1.run.trans H2.run) le_rfl ?_).mono (by omega) fun _ _ _ _ _ h => h
  refine AmtS.bind (hB nds c tl 2 (k - 1) 0 l u2 plain le_rfl fl E2 H2.pc A2 mz2 la2 evl pdl) (by omega) ?_
  rintro t ⟨l', nl, ul⟩ κ2 m2' hκ2 ⟨Et, gt, ot, cht, pct, At, mzt, ent, use, nodup, ulb, nll, hm2, hk2⟩
  have n23 : ∀ j, Sub 3 j → ¬ Sub 2 j := fun j h3 h2 => sub_ne h2 h3
  obtain ⟨t1, T1, c8, mt1⟩ := uS1 t pct
  rw [if_pos (by rw [At.1]; decide)] at T1
  have At1 : AtN (s54T nds) t1 3 := ⟨by rw [c8, At.1]; rfl, by rw [T1.keep .x9, At.2]; rfl⟩
  have Et1 : SEnv nds t1 := Et.keepC T1.regs (by decide) mt1
  have la3 : S54LazyAt (s54T nds) t1 tr 3 r.es.length r := by
    have h := la.2.2.2.2.2.2
    rw [show min (st / 2) r.es.length = r.es.length by omega] at h
    have h2 := lazy_fr (A := fun _ => False) (Fr.of_eq mm2) (fun _ h => h.elim) fr' (by decide) (fun _ _ => by decide) h
    have h3 := lazy_chgB cht fr' (by decide) n23 h2
    exact lazy_fr (A := fun _ => False) (Fr.of_eq mt1) (fun _ h => h.elim) fr' (by decide) (fun _ _ => by decide) h3
  have mzt1 : MarkZ t1 := fun i hi => (mt1 _).trans (mzt i hi)
  refine (AmtS.steps (k1 := 3) (K := (W tl 2 - cL * tot l) + (W tr 3 - cL * tot r) + 999994 - κ2 - 3) T1.run le_rfl ?_).mono
    (by omega) fun _ _ _ _ _ h => h
  refine AmtS.bind (hB nds c tr 3 (k - 1) 1 r t1 plain (by decide) fr' Et1 T1.pc At1 mzt1 la3 evr pdr) (by omega) ?_
  rintro v ⟨r', nr, ur⟩ κ3 m3' hκ3 ⟨Ev, gv, ov, chv, pcv, Av, mzv, env, usev, nodupv, urb, nrl, hm3, hk3⟩
  obtain ⟨v1, V1, d8, mv1⟩ := uS1 v pcv
  rw [if_neg (by rw [Av.1]; decide)] at V1
  obtain ⟨v2, V2, e8', e9', mv2⟩ := uS2 v1 V1.pc
  rw [if_pos (by rw [d8, Av.1]; decide)] at V2
  have mmv : ∀ a, v2.getMem a = v.getMem a := fun a => (mv2 a).trans (mv1 a)
  have Ev2 : SEnv nds v2 := Ev.keepC (cl := [.x5, .x8, .x9]) (V1.regs.trans V2.regs (by simp) (by simp)) (by decide) mmv
  obtain ⟨e2t, l2t⟩ := entT_top (by decide) ent
  obtain ⟨e3v, l3v⟩ := entT_top (by decide) env
  have ulb' : ∀ j ∈ ul, j < (s54T nds).room 2 := fun j hj => by have := ulb j hj; omega
  have u2t : Bkt 48 t ((s54T nds).ub 2) ((s54T nds).eb 2) ul := by
    have h := use; unfold S54UseB at h; rwa [if_pos (by decide)] at h
  have u3v : S54Bkts 48 v ((s54T nds).ub 3) ((s54T nds).eb 3) ((s54T nds).bt 3) r'.es ur := by
    have h := usev; unfold S54UseB at h; rwa [if_neg (by decide)] at h
  have n32 : ¬ Sub 3 2 := fun h => sub_ne (Sub.reflZ 2) h
  have I : RootIn nds l' r' ul ur v2 :=
    ⟨Ev2, by rw [e8', d8, Av.1]; decide, by rw [e9', V1.keep .x9, Av.2, show (s54T nds).row 3 = KG_SP69 + 64 from rfl]; exact sub64,
     ents_hi (HiEq.of_eq mmv) nd2 (ents_chgB chv (by decide) (by decide) n32 (ents_hi (HiEq.of_eq mt1) nd2 e2t l2t) l2t) l2t,
     ents_hi (HiEq.of_eq mmv) nd3 e3v l3v, l2t, l3v,
     bkt_mem mmv (bkt2_chgB chv (bkt_mem mt1 u2t) ulb'), bkts_mem mmv urb u3v, ulb, urb⟩
  obtain ⟨w, ns, cs, hns, Rw, gw', frw, res⟩ := rootS I V2.pc
  have ull : ul.length ≤ 22528 := (len_le nodup ulb').trans rm2
  have Ew : SEnv nds w := Ev2.fr (fun q hq => gw' q (by revert q; decide)) frw
    (fun a h => by unfold RtW at h; unfold EnvZ; omega)
  have steps : SafeSteps s54KgImage v (3 + 5 + ns) _ w := (V1.run.trans V2.run).trans Rw
  rcases res with ⟨hp, pw⟩ | ⟨x, y, P, hp, pw, sx, sy⟩
  · refine (AmtS.steps (k1 := 3 + 5 + ns) (K := 0) steps le_rfl (AmtS.pure ?_)).mono (by omega) fun _ _ _ _ _ h => h
    rw [hp]
    refine ⟨post_none Ew ?_ pw, by omega⟩
    have z1 := (z.eq mm2).out (nds := nds) ot
    have z2 := ((z1.eq mt1).out (nds := nds) ov).eq mmv
    exact z2.fr frw (fun a h => by unfold RtW at h; omega)
  · have hx : x ∈ ul ∧ y ∈ ur := pairs_mem (p := (x, y)) (by rw [hp]; exact List.mem_cons_self ..)
    have HE := HiEq.of_fr frw (fun a h => by unfold RtW at h; omega)
    obtain ⟨t', n', c', hn', R', post⟩ := pickP Ew pw (ents_hi HE nd2 I.e2 I.l2) (ents_hi HE nd3 I.e3 I.l3)
      (ulb x hx.1) (urb y hx.2) I.l2 I.l3 sx sy
    refine (AmtS.steps (k1 := 3 + 5 + ns + n') (K := 0) (steps.trans R') le_rfl (AmtS.pure ?_)).mono (by omega)
      fun _ _ _ _ _ h => h
    rw [hp]
    exact ⟨post, by omega⟩


/-! ### The top theorem -/

theorem atE_self : ∀ (st : PSt) (i : Nat), S54AtE st i i st.es
  | .tip _, _ => ⟨rfl, rfl⟩
  | .join .., _ => .inl ⟨rfl, rfl⟩

theorem ents_fr {nds : List (List Node)} {A : Nat → Prop} {s u : MachineState} (h : Fr A s u)
    (hA : ∀ a, A a → ¬ (a % 8 = 0 ∧ 0x190000 ≤ a ∧ a < S54_ENT_HI)) {j : Nat} (nd : (s54T nds).Nd j)
    {es : List PEnt} (he : EntsAt s ((s54T nds).eb j) es) (hl : es.length ≤ (s54T nds).room j) :
    EntsAt u ((s54T nds).eb j) es := fun y hy => by
  obtain ⟨-, e8, e1, e2⟩ := s54_eb_ok nds nd
  have kp : ∀ z, z % 8 = 0 → z < 24 → gw u ((s54T nds).eb j + 24 * y + z) = gw s ((s54T nds).eb j + 24 * y + z) := fun z h8 hz =>
    h _ (by unfold S54_ENT_HI at e2; omega) fun x => hA _ x ⟨by omega, by omega, by omega⟩
  have e := he y hy
  unfold EntAt Val Sr.lw at e ⊢
  have k0 := kp 0 (by decide) (by decide); have k8 := kp 8 (by decide) (by decide); have k16 := kp 16 (by decide) (by decide)
  simp only [Nat.add_zero] at k0
  simp only [gw] at k0 k8 k16
  rw [k0, k8, k16]; exact e

theorem markZ_fr {A : Nat → Prop} {s u : MachineState} (h : Fr A s u) (hA : ∀ a, A a → ¬ (0x124000 ≤ a ∧ a < 0x130000))
    (mz : MarkZ s) : MarkZ u := fun i hi => by
  have : aMK = 0x124000 := rfl
  exact (h _ (by omega) fun x => hA _ x ⟨by omega, by omega⟩).trans (mz i hi)

/-- Total budget of the search. -/
def topB (cL c0 : Nat) (W : Tr → Nat → Nat) (tl tr : Tr) : Nat :=
  11 + (cL * (tl.hardAt + tr.hardAt) + c0) + W tl 2 + W tr 3 + 20000000

theorem fillS {cL : Nat} {W : Tr → Nat → Nat} (hB : S54BatchTop' W cL) {nds : List (List Node)} {c : Ctx} (plain : Signer.Plain c)
    {β n k : Nat} {tl tr : Tr} (f : Fits (s54T nds) c (.join β n tl tr) 1 k 0) {l r : PSt} {st : Nat}
    {q : List (Nat × Nat)} {u : MachineState} (E : SEnv nds u)
    (la : S54LazyAt (s54T nds) u (.join β n tl tr) 1 0 (.join [] l r st q))
    (el : l.es.length = (st + 1) / 2) (er : r.es.length = st / 2) (evl : Even tl l) (evr : Even tr r)
    (pdl : Pd tl l) (pdr : Pd tr r) (mz : MarkZ u) (z : Z4 u)
    (hpc : match q with
      | [] => u.pc = ad MB 79
      | p :: _ => u.pc = ad MB 36 ∧ u.getReg .x9 = BitVec.ofNat 64 KG_SP69 ∧
          u.getReg .x10 = BitVec.ofNat 64 p.1 ∧ u.getReg .x11 = BitVec.ofNat 64 p.2) :
    AmtS u (match q, l.twins || r.twins with
        | p :: _, false => pure (some (l.pick p.1, r.pick p.2))
        | _, _ => do
            let (l', _, ul) ← batchP c tl (k - 1) 0 l
            let (r', _, ur) ← batchP c tr (k - 1) 1 r
            pure ((pairsP β l' r' ul ur).head?.map fun p => (l'.pick p.1, r'.pick p.2)))
      ((W tl 2 - cL * tot l) + (W tr 3 - cL * tot r) + 19000000) fun w y κ m =>
        Post w y ∧ m + tot l + tot r ≤ tl.hardAt + tr.hardAt := by
  have fl : Fits (s54T nds) c tl 2 (k - 1) 0 := f.2.2.2.2.2.1
  have fr' : Fits (s54T nds) c tr 3 (k - 1) 1 := f.2.2.2.2.2.2
  have nd2 : (s54T nds).Nd 2 := ⟨le_rfl, by change 2 < 2 * 412; decide⟩
  have nd3 : (s54T nds).Nd 3 := ⟨by decide, by change 3 < 2 * 412; decide⟩
  have tl1 := Top.tot_hard evl
  have tr1 := Top.tot_hard evr
  cases q with
  | nil =>
    exact (phase2 hB plain f E hpc la el er evl evr pdl pdr mz z).mono (by omega) fun _ _ _ _ _ h => h
  | cons p q =>
    obtain ⟨hpc, r9, r10, r11⟩ := hpc
    have k19 := E.s3
    obtain ⟨u1, H1, m1⟩ := tS u hpc (by rw [k19]; exact okW (by decide) (by decide)) (by rw [k19]; exact okW (by decide) (by decide))
    rw [k19, r10, r11] at m1
    have fr1 : Fr RtW u u1 := fun a ha hn => by
      have hn' : ¬ (a = 0x50058 ∨ a = 0x50078) := hn
      rw [show gw u1 a = u1.getMem (BitVec.ofNat 64 a) from rfl, m1, if_neg (by rw [show (0x50000#64 : Word) + 120#64 = BitVec.ofNat 64 0x50078 from rfl, ofNat_inj ha (by decide)]; omega),
        if_neg (by rw [show (0x50000#64 : Word) + 88#64 = BitVec.ofNat 64 0x50058 from rfl, ofNat_inj ha (by decide)]; omega)]
    obtain ⟨u2, H2, a8, a27, m2⟩ := twA u1 H1.pc
    have fr2 : Fr RtW u u2 := fun a ha hn => (m2 _).trans (fr1 a ha hn)
    have E2 : SEnv nds u2 := E.fr (fun q hq => (H2.regs q (by revert q; decide)).trans (H1.regs q (by simp))) fr2
      (fun a h => by unfold RtW at h; unfold EnvZ; omega)
    have la2 := lazy_fr fr2 (fun a h => by unfold RtW at h; unfold OwnZ S54_TAB_LO S54_TAB_HI S54_ENT_HI; omega) f le_rfl (fun _ h => by cases h) la
    have L2 : LvP u2 2 := ⟨1, le_rfl, by rw [a27]; rfl, by rw [H2.keep .x9, H1.keep .x9, r9], by decide, by decide⟩
    have sm : ∀ j es, S54AtE (.join [] l r st (p :: q)) 1 j es → 2 ≤ j → es.length ≤ Top.cc (s54T nds) j := by
      rintro j es (⟨rfl, -⟩ | h | h) j2
      · omega
      · exact s54_small_of fl le_rfl evl j es h
      · exact s54_small_of fr' (by decide) evr j es h
    obtain ⟨v, ns, cs, hns, R, G, Ev, res⟩ := tw_loop f sm 822 2 u2 rfl le_rfl E2 la2 H2.pc (by rw [a8]) L2
    have hns' := twB_le
    have pq := la.2.2.2.2.1 p (List.mem_cons_self ..)
    rcases res with ⟨pv, frv, nd⟩ | ⟨pv, lav, frv, j, es, j2, hj, nd⟩
    · -- no twins: pick
      have tw : (l.twins || r.twins) = false := by
        rw [Bool.or_eq_false_iff, s54_twins_iff l 2, s54_twins_iff r 3]
        refine ⟨fun j es h => ?_, fun j es h => ?_⟩
        · obtain ⟨a1, a2, -⟩ := S54AtE.nd fl la.2.2.2.2.2.1 h
          exact nd j a1 (by change j < 2 * 412 at a2; omega) es (.inr (.inl h))
        · obtain ⟨a1, a2, -⟩ := S54AtE.nd fr' la.2.2.2.2.2.2 h
          exact nd j (by omega) (by change j < 2 * 412 at a2; omega) es (.inr (.inr h))
      rw [tw]
      obtain ⟨rd2, N2⟩ := S54LazyAt.node le_rfl la (.inr (.inl (atE_self l 2))) le_rfl
      obtain ⟨rd3, N3⟩ := S54LazyAt.node le_rfl la (.inr (.inr (atE_self r 3))) (by decide)
      have hA : ∀ a, TwS a → ¬ (a % 8 = 0 ∧ 0x190000 ≤ a ∧ a < S54_ENT_HI) := fun a h => by
        unfold TwS S54_SP_F KG_SP69 at h; unfold S54_ENT_HI at *; omega
      have hR : ∀ a, RtW a → ¬ (a % 8 = 0 ∧ 0x190000 ≤ a ∧ a < S54_ENT_HI) := fun a h => by unfold RtW at h; omega
      have e2 := ents_fr frv hA nd2 (ents_fr fr2 hR nd2 N2.ents N2.room) N2.room
      have e3 := ents_fr frv hA nd3 (ents_fr fr2 hR nd3 N3.ents N3.room) N3.room
      have s2 : gw v 0x50058 = BitVec.ofNat 64 p.1 :=
        (frv _ (by decide) (by unfold TwS S54_SP_F KG_SP69; omega)).trans ((m2 _).trans (by
          show u1.getMem _ = _
          rw [m1, if_neg (by decide), if_pos (by decide)]))
      have s3 : gw v 0x50078 = BitVec.ofNat 64 p.2 :=
        (frv _ (by decide) (by unfold TwS S54_SP_F KG_SP69; omega)).trans ((m2 _).trans (by
          show u1.getMem _ = _
          rw [m1, if_pos (by decide)]))
      obtain ⟨t, n', c', hn', R', post⟩ := pickP Ev pv e2 e3 pq.1 pq.2 N2.room N3.room s2 s3
      refine (AmtS.steps (k1 := 2 + 2 + ns + n') (K := 0) (((H1.run.trans H2.run).trans R).trans R') le_rfl
        (AmtS.pure ⟨post, by omega⟩)).mono (by omega) fun _ _ _ _ _ h => h
    · -- a twin: second phase
      have tw : (l.twins || r.twins) = true := by
        by_contra h
        have h' : (l.twins || r.twins) = false := by simpa using h
        rw [Bool.or_eq_false_iff, s54_twins_iff l 2, s54_twins_iff r 3] at h'
        rcases hj with ⟨rfl, -⟩ | h | h
        · omega
        · exact nd (h'.1 j es h)
        · exact nd (h'.2 j es h)
      rw [tw]
      have mzv : MarkZ v := markZ_fr frv (fun a h => by unfold TwD TwS S54_SP_F KG_SP69 S54_ENT_HI at h; omega)
        (markZ_fr fr2 (fun a h => by unfold RtW at h; omega) mz)
      have zv : Z4 v := (z.fr fr2 (fun a h => by unfold RtW at h; omega)).fr frv
        (fun a h => by unfold TwD TwS S54_SP_F KG_SP69 S54_ENT_HI at h; omega)
      refine (AmtS.steps (k1 := 2 + 2 + ns) ((H1.run.trans H2.run).trans R) le_rfl
        ((phase2 hB plain f Ev pv lav el er evl evr pdl pdr mzv zv).mono le_rfl fun _ _ _ _ _ h => h)).mono (by omega)
        fun _ _ _ _ _ h => h

theorem s54_ms_search_of' {cL c0 cB : Nat} {W : Tr → Nat → Nat} (hL : S54LazyTop' cL c0) (hB : S54BatchTop' W cB)
    (hW : S54BudgetOK cL c0 W) : S54MsSpec2 := by
  intro seed lv s hOut hpc hsp hgp htab hstg hz8 hz48 hz56 hz1 hz2
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have F := s54T_fits lv.1 fun lf h => (hstg lf h).1
  obtain ⟨β, n, tl, tr, hsh⟩ : ∃ β n tl tr, htShape 3 = .join β n tl tr := by
    cases h : htShape 3 with
    | tip r => rw [h] at F; exact absurd F.1 (by rw [s54T_tip0]; decide)
    | join β n tl tr => exact ⟨β, n, tl, tr, rfl⟩
  rw [hsh] at F
  rw [hsh]
  obtain ⟨hb1, hb2⟩ := hW β n tl tr hsh
  -- entry
  obtain ⟨s1, H1, e2, e9, e18, e19, e20, e21, e23, e22, e8, e24, m1⟩ := enS s hpc
    (by rw [hsp]; exact ok_hi (a := 0xfffd30) (by decide) (by decide) (by decide))
    (by rw [hsp]; exact ok_hi (a := 0xfffd38) (by decide) (by decide) (by decide))
  have t0 : s.getMem 0xfffd30#64 = 412#64 := (htab 0 (by decide)).trans (by decide)
  have t1 : s.getMem (0xfffd30#64 + 8#64) = 5#64 := (htab 1 (by decide)).trans (by decide)
  rw [hsp] at e2 e9 e20 e21 e23
  rw [t0] at e20 e23
  rw [t1] at e21
  have E1 : SEnv lv.1 s1 :=
    ⟨e2.trans (by decide), (H1.keep .x3).trans hgp, e18, e19, e20, e21, e22, e23.trans (by decide),
     fun i hi => (m1 _).trans (htab i hi), TipStaged128.frame hstg fun a _ _ _ => m1 _,
     (m1 _).trans hz8, (m1 _).trans hz48, (m1 _).trans hz56⟩
  have la1 := s54_lazy_init (s := s1) (fun a h1 h2 => (m1 a).trans (hz2 a (by omega) (by unfold S54_TAB_HI at h2; omega))) F
  have mz1 : MarkZ s1 := fun i hi => by
    have : aMK = 0x124000 := rfl
    exact (m1 _).trans (hz2 _ (by rw [tnat (by omega)]; omega) (by rw [tnat (by omega)]; omega))
  have z1 : Z4 s1 := ⟨(m1 _).trans (hz1 _ (by decide) (by decide)), (m1 _).trans (hz1 _ (by decide) (by decide)),
    (m1 _).trans (hz1 _ (by decide) (by decide)), (m1 _).trans (hz1 _ (by decide) (by decide))⟩
  -- the lazy phase, then the rest
  have A : AmtS s (searchP (htCtx 3 0 lv.1) (.join β n tl tr) (htHeight 3)) (topB cL c0 W tl tr)
      fun t top κ m => Post t top ∧ m ≤ tl.hardAt + tr.hardAt := by
    refine (AmtS.steps (k1 := 11) (K := topB cL c0 W tl tr - 11) H1.run le_rfl ?_).mono (by unfold topB; omega)
      fun _ _ _ _ _ h => h
    unfold searchP
    refine AmtS.bind ((hL lv.1 _ β n tl tr _ s1 (plain_ht 3 0 lv.1) F E1 H1.pc e8 (e9.trans rfl) (e24.trans rfl) la1).inv
      (top_pd _ β n _ tl tr _ 0 1)) (by unfold topB; omega) ?_
    rintro u ⟨ok, ⟨l, r, st, q⟩⟩ κ1 m1' hκ1 ⟨⟨Eu, gu, ou, chu, lau, el, er, evl, evr, hm, hκ, hpcu⟩, pd⟩
    have tl1 := Top.tot_hard evl
    have tr1 := Top.tot_hard evr
    have mzu : MarkZ u := fun i hi => by
      have : aMK = 0x124000 := rfl
      refine (chg_keep chu (by omega) (by unfold Scr; simp only [s54T, S54_SP_F, KG_SP69]; omega) (by omega) fun j hj ho => ?_).trans (mz1 i hi)
      exact own_nowork hj ho (.inl ⟨by omega, by omega⟩)
    have zu : Z4 u := z1.out ou
    exact (fillS hB (plain_ht 3 0 lv.1) F Eu lau el er evl evr pd.2.1 pd.2.2 mzu zu (by cases q <;> exact hpcu)).mono (by unfold topB; omega)
      fun _ _ _ _ _ ⟨p, h⟩ => ⟨p, by omega⟩
  refine A.conseq (by unfold topB KG_SR_STEPS; omega) fun t top c ⟨k, hk, hs, p, hm⟩ _ => ?_
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13⟩ := p
  exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, by unfold KG_SR_BL; omega⟩
/-- The concrete budget: B's batch budget `s54W_B` plus a lazy bound of `3·10^8` fits `S54BudgetOK`. -/
theorem s54_budget_of {cL c0 : Nat}
    (hL : ∀ β n tl tr, htShape 3 = .join β n tl tr → cL * (tl.hardAt + tr.hardAt) + c0 ≤ 300000000) :
    S54BudgetOK cL c0 s54W_B := fun β n tl tr h => by
  obtain ⟨b1, b2⟩ := s54_budget_B β n tl tr h
  have := hL β n tl tr h
  exact ⟨by omega, b2⟩

/-- The search contract from the lazy interface, B's batch theorem and a lazy bound. -/
theorem s54_ms_search_B {cL c0 : Nat} (hL : S54LazyTop' cL c0) (hJ : S54JoinStmt)
    (hb : ∀ β n tl tr, htShape 3 = .join β n tl tr → cL * (tl.hardAt + tr.hardAt) + c0 ≤ 300000000) : S54MsSpec2 :=
  s54_ms_search_of' hL (s54_batch_top_of_join hJ) (s54_budget_of hb)




end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch

/-- The search contract, given only the join step of the second phase. -/
theorem s54_ms_search_safe_of_join (hJ : S54JoinStmt) : S54MsSpec2 :=
  s54_ms_search_B s54_lazy_top hJ s54_lazy_budget

end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch

/-! # The join step (`S54JoinStmt`) and the search contract -/

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolfCandidate.S2769.Top

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
-- (JR1)

/-! # Join: `ms_read` at a child after its second phase (`S54NodeK`) -/

theorem _root_.ShrincsGolfCandidate.S2769.Machine.S54Kg.S54NodeK.frameW {nds : List (List Node)} {s t : MachineState} {i rd : Nat} {es : List PEnt}
    (hi : (s54T nds).Nd i)
    (hm : ∀ a, S54Own (s54T nds) i a → ¬ (Tab.sa i + 8 ≤ a ∧ a < Tab.sa i + 32) →
      t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a))
    (h : S54NodeK (s54T nds) s i rd es) : S54NodeK (s54T nds) t i rd es := by
  have hr := h.room
  have hhi : i < 824 := hi.2
  have he : ∀ j < es.length, ∀ z < 24,
      t.getMem (BitVec.ofNat 64 ((s54T nds).eb i + 24 * j + z)) =
      s.getMem (BitVec.ofNat 64 ((s54T nds).eb i + 24 * j + z)) := fun j hj z hz =>
    hm _ (Or.inr ⟨hi, Or.inl ⟨by omega, by omega⟩⟩) (by have := s54_eb_ok nds hi; simp only [Tab.sa, S54_ENT_HI] at *; omega)
  have hl : ∀ j < es.length, Sr.lw t ((s54T nds).eb i) j = Sr.lw s ((s54T nds).eb i) j :=
    fun j hj => by unfold Sr.lw; rw [he j hj 16 (by omega)]
  have hf : ∀ f, ∀ j < es.length, Sr.fld f t ((s54T nds).eb i) j = Sr.fld f s ((s54T nds).eb i) j :=
    fun f j hj => by unfold Sr.fld; rw [hl j hj]
  have hm_le := (s54_mod_ok nds hi).2.1
  refine ⟨(hm _ (Or.inl ⟨le_rfl, by omega⟩) (by omega)).trans h.cnt, hr, h.le, fun j hj => ?_,
    fun j hj h' => (hf _ j hj).trans (h.nx j hj h'), ?_⟩
  · obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h.ents j hj
    exact ⟨⟨(he j hj 0 (by omega)).trans h1, (he j hj 8 (by omega)).trans h2, h3⟩, by rw [hl j hj]; exact h4, h5⟩
  · refine S54Bkts.frameZ (fun j hj => he j hj 16 (by omega)) (fun x hx => ?_)
      (fun j hj => (List.mem_range.mp hj).trans_le h.le) h.bk
    exact hm _ (Or.inr ⟨hi, Or.inr (.inl ⟨by omega, by change _ < _ + 8 * s54Alloc i; have : x < s54Alloc i := Nat.lt_of_lt_of_le hx hm_le; omega⟩)⟩)
      (by have := s54_lb_ok nds hi; simp only [Tab.sa, S54_TAB_LO] at *; omega)

theorem jm_read {nds : List (List Node)} {s : MachineState} (hpc : s.pc = S54_PC_ms_read) (hE : SEnv nds s)
    {p c d st j rd n : Nat} {es es' : List PEnt} (h1 : 1 ≤ p) (h2 : p < 412) (hc : c = 2 * p + st % 2) (hd : d = 2 * p + (st + 1) % 2)
    (hA : AtN (s54T nds) s c) (r10 : s.getReg .x10 = BitVec.ofNat 64 j)
    (hn : s.getMem (BitVec.ofNat 64 (Tab.sa p)) = BitVec.ofNat 64 n) (hst : s.getMem (BitVec.ofNat 64 (Tab.sa p + 8)) = BitVec.ofNat 64 st)
    (hst64 : st + 1 < 2 ^ 64)
    (hp2 : 2 ≤ p) (hN : S54NodeK (s54T nds) s c j es) (hj : j < es.length) (hD : S54NodeK (s54T nds) s d rd es') :
    ∃ t k cyc, k ≤ 75 ∧ SafeSteps s54KgImage s k cyc t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ AtS (s54T nds) t p n ∧
      S54NodeK (s54T nds) t c (j + 1) es ∧ S54NodeK (s54T nds) t d rd es' ∧
      t.getMem (BitVec.ofNat 64 (Tab.sa p + 8)) = BitVec.ofNat 64 (st + 1) ∧
      WaitAt (s54T nds) t p (st + 1) ((inResidue ((s54T nds).bt c) es' (List.range rd) ((es.getD j default).v.toNat % (s54T nds).bt c)).map
        fun k => if (st + 1) % 2 = 1 then (j, k) else (k, j)) ∧
      RegsPreserved [.x5, .x6, .x7, .x8, .x9, .x10, .x13, .x14, .x15, .x24, .x25, .x28, .x29, .x30, .x31] s t ∧
      (∀ a, a < MEMORY_BYTES → ¬ (0xfffca0 + 112 ≤ a ∧ a < 0xfffca0 + 144) → ¬ (S54Own (s54T nds) c a ∧ ¬ (Tab.sa c ≤ a ∧ a < Tab.sa c + 32)) →
        ¬ (Tab.sa p + 8 ≤ a ∧ a < Tab.sa p + 32) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) ∧
      MemEqOutside (S54Wr (s54T nds)) s t ∧
      (∀ a, (s54T nds).ub c ≤ a → a < (s54T nds).ub c + 8 * s54Alloc c → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) ∧
      SameF 48 s t ((s54T nds).eb c) es.length := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hV : VM_LO = 0xf80000 := rfl
  have hVH : VM_HI = 0xfc0000 := rfl
  have hEH : S54_ENT_HI = 0x58c000 := rfl
  have hTL : S54_TAB_LO = 0x5b8000 := rfl
  have hTH : S54_TAB_HI = 0xddf000 := rfl
  have hSP : S54_SP_F = 0xfffca0 := rfl
  have hs : ∀ i, Tab.sa i = 0x110000 + 32 * i := fun _ => rfl
  have hst2 : st % 2 < 2 := Nat.mod_lt _ (by omega)
  have hcN : (s54T nds).Nd c := ⟨by omega, by change c < 2 * 412; omega⟩
  have hdN : (s54T nds).Nd d := ⟨by omega, by change d < 2 * 412; omega⟩
  have hcd : c ≠ d := by omega
  have hxor : c ^^^ 1 = d := by
    have a1 : (c ^^^ 1) / 2 = c / 2 := by rw [Nat.xor_div_two]; simp
    have a2 : (c ^^^ 1) % 2 = (c + 1) % 2 := Nat.xor_mod_two_eq
    omega
  have hlg : d.log2 = c.log2 := by rw [hc, hd, log2_kid54 h1 hst2, log2_kid54 h1 (Nat.mod_lt _ (by omega))]
  have hlgp : c.log2 = p.log2 + 1 := by rw [hc, log2_kid54 h1 hst2]
  have cp : c / 2 = p := by omega
  obtain ⟨rP, lg1, lg10, -, -⟩ := s54_nodeRow (i := c) ⟨by omega, by omega⟩
  obtain ⟨eb1, e8, e0, eB⟩ := s54_eb_ok nds hcN
  obtain ⟨ebD1, eD8, eD0, eDB⟩ := s54_eb_ok nds hdN
  obtain ⟨lb1, l8, lL, lH⟩ := s54_lb_ok nds hcN
  obtain ⟨lbD1, lD8, lDL, lDH⟩ := s54_lb_ok nds hdN
  obtain ⟨m1, mA, mX, m20, mW⟩ := s54_mod_ok nds hcN
  obtain ⟨rc1, rc2, -, rc4⟩ := s54_room_le nds hcN
  obtain ⟨rd1, rd2, -, rd4⟩ := s54_room_le nds hdN
  have btc : (s54T nds).bt c = s54Mod c := rfl
  have btd : s54Mod d = s54Mod c := by rw [← hxor]; exact mX
  have shd : s54Sh d = s54Sh c := by unfold s54Sh; rw [hlg]
  set m := s54Mod c with hm
  obtain ⟨r8, r9⟩ := hA
  have rowc : (s54T nds).row c = (s54T nds).row p + 64 := by unfold Tab.row; rw [hlgp]; ring
  have rB := rowB nds (i := c) (by omega) (by omega)
  have rowv : (s54T nds).row c = 0xfffd30 + 64 * c.log2 := rfl
  -- the row words
  have W : ∀ k < 8, k ≠ 6 → s.getMem (s.getReg .x9 + BitVec.ofNat 64 (8 * k)) = (s54T nds).w c.log2 k := fun k hk h6 => by
    rw [r9, ad8]; exact lz_rowT hE (by omega) (by omega) hk h6
  have W0 : s.getMem (s.getReg .x9) = (s54T nds).w c.log2 0 := by
    have := W 0 (by omega) (by omega); rwa [show (BitVec.ofNat 64 (8 * 0) : Word) = 0#64 from rfl, BitVec.add_zero] at this
  have Wk : ∀ k < 8, k ≠ 6 → ∀ q : Word, q = BitVec.ofNat 64 (8 * k) → s.getMem (s.getReg .x9 + q) = (s54T nds).w c.log2 k :=
    fun k hk h6 q hq => hq ▸ W k hk h6
  -- the entry
  set v := (es.getD j default).v with hv
  obtain ⟨⟨V0, V1, V2⟩, -, -, -⟩ := hN.ents j hj
  have hx : v.toNat % m < m := Nat.mod_lt _ (by omega)
  set x := v.toNat % m with hxd
  obtain ⟨BW, BC⟩ := hN.bk x hx
  obtain ⟨DW, DC⟩ := hD.bk x (by rw [show (s54T nds).bt d = s54Mod d from rfl, btd]; exact hx)
  set l := inResidue m es (List.range j) x with hl
  set ps := inResidue m es' (List.range rd) x with hps
  replace BW : s.getMem (BitVec.ofNat 64 ((s54T nds).lb c + 8 * x)) = BitVec.ofNat 64 (hd1 l + 2 ^ 32 * hd1 l.reverse) := BW
  replace BC : Chain 32 s ((s54T nds).eb c) l := BC
  rw [show (s54T nds).bt d = m from btd, ← hps] at DW DC
  have lL : ∀ k ∈ l, k < j := fun k hk => List.mem_range.mp (List.mem_filter.mp hk).1
  have psL : ∀ k ∈ ps, k < rd := fun k hk => List.mem_range.mp (List.mem_filter.mp hk).1
  have hNl := hN.le
  have hNr := hN.room
  have hDr := hD.room
  have hDl := hD.le
  have dl1 := lz_hd1_le (n := j) lL
  have dl2 := lz_hd1_le (l := l.reverse) (n := j) (fun k hk => lL k (List.mem_reverse.mp hk))
  have dp1 := lz_hd1_le (n := rd) psL
  have dp2 := lz_hd1_le (l := ps.reverse) (n := rd) (fun k hk => psL k (List.mem_reverse.mp hk))
  -- separation of the two children
  have sepE := lz_sep_rng (nds := nds) (i := c) (j := d) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hcd
    (x := (s54T nds).eb c) (y := (s54T nds).eb c + 24 * (s54T nds).room c) (x' := (s54T nds).eb d) (y' := (s54T nds).eb d + 24 * (s54T nds).room d)
    (fun a a1 a2 => Or.inr ⟨hcN, Or.inl ⟨a1, a2⟩⟩) (fun a a1 a2 => Or.inr ⟨hdN, Or.inl ⟨a1, a2⟩⟩) (by omega) (by omega)
  have sepL := lz_sep_rng (nds := nds) (i := c) (j := d) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hcd
    (x := (s54T nds).lb c) (y := (s54T nds).lb c + 8 * s54Alloc c) (x' := (s54T nds).lb d) (y' := (s54T nds).lb d + 8 * s54Alloc d)
    (fun a a1 a2 => Or.inr ⟨hcN, Or.inr (Or.inl ⟨a1, a2⟩)⟩) (fun a a1 a2 => Or.inr ⟨hdN, Or.inr (Or.inl ⟨a1, a2⟩)⟩)
    (by have := Nat.two_pow_pos (s54Sh c - 3); unfold s54Alloc; omega) (by have := Nat.two_pow_pos (s54Sh d - 3); unfold s54Alloc; omega)
  have aD : s54Alloc d = s54Alloc c := by unfold s54Alloc; rw [shd]
  rw [aD] at sepL lDH
  have hmk : c < 206 → s.getMem (s.getReg .x9 + 24#64) = BitVec.ofNat 64 (m + (if c < 206 then 2 ^ 64 % m else 0) * 2 ^ 32) ∧
      (if c < 206 then 2 ^ 64 % m else 0) = 2 ^ 64 % m := by
    intro hlt
    have hm' : m = mMod 3 c.log2 := by rw [hm]; unfold s54Mod; rw [if_pos hlt]
    have h64 := pow64_mod c.log2 (by have := (Nat.log2_lt (by omega)).mpr (show c < 2 ^ 8 by omega); omega)
    rw [← hm'] at h64
    refine ⟨?_, by rw [if_pos hlt]⟩
    rw [Wk 3 (by omega) (by omega) _ rfl, mW hlt, if_pos hlt, h64]
    split_ifs <;> rfl
  -- the call
  have R := s54_ms_read_safe s hpc c j ((s54T nds).eb c) ((s54T nds).lb c) ((s54T nds).lb d) m
    (if c < 206 then 2 ^ 64 % m else 0) (s54Sh c) st n (hd1 ps) v (by omega) (by omega) (by omega) m1 m20
    (by split_ifs <;> [exact Nat.mod_lt _ (by omega); omega]) rP.sh_hi hst64
    r8 hE.s2 hE.s6 hE.s7 r10 (by rw [hE.sp, tn (by omega)]; omega) (by rw [hE.sp, tn (by omega)]; omega) (by rw [hE.sp, tn (by omega)]; omega)
    (by rw [r9, tn (by omega), rowv]; omega) (by rw [r9, tn (by omega)]; omega) (by rw [r9, tn (by omega), rowv]; omega)
    (fun idx hidx => by
      rw [r9, hE.sp, ad8, ad8, ad8]
      exact ⟨ne' (by omega) (by omega) (by omega), ne' (by omega) (by omega) (by omega)⟩)
    (by rw [Wk 1 (by omega) (by omega) _ rfl, W0]; exact eb1)
    hmk
    (fun hge => by rw [hm]; unfold s54Mod; rw [if_neg (by omega)])
    (by rw [Wk 5 (by omega) (by omega) _ rfl]; unfold s54Sh s54N; rw [w_ne6 nds (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq])
    (by rw [Wk 4 (by omega) (by omega) _ rfl]; exact lb1)
    (by rw [Wk 4 (by omega) (by omega) _ rfl, hxor, ← shd, ← hlg]; exact lbD1)
    e8 (by omega) l8 (by have := mA; omega) lD8 (by have := mA; omega)
    ⟨by rw [cp]; omega, by rw [cp]; omega, by rw [cp]; omega⟩
    (by rcases sepL with h | h <;> [left; right] <;> omega)
    V0 V1 V2
    ⟨hd1 l, hd1 l.reverse, by omega, by omega, by rw [BW, Nat.mul_comm], fun _ => ⟨by omega, by omega, by omega⟩⟩
    ⟨hd1 ps.reverse, by omega, by omega, by rw [DW, Nat.mul_comm]⟩
    (by rw [cp]; exact hn) (by rw [cp]; exact hst)
  dsimp only at R
  obtain ⟨t, kst, cyc, hk75, -, run, pc, t8, t9, t24, t25, mP8, mP16, mP24, bw, fz, regs, mo⟩ := R
  rw [hE.sp, tn (by omega)] at mo
  have htl : (s.getMem (BitVec.ofNat 64 ((s54T nds).lb c + 8 * x))).toNat / 2 ^ 32 = hd1 l.reverse := by
    rw [BW, bv_ofNat_toNat_of_lt (by omega)]; omega
  rw [htl] at bw fz mo
  have hF : (s54T nds).F = 0xfffca0 := rfl
  have keepA : ∀ a, a < MEMORY_BYTES → ¬ (0xfffca0 + 112 ≤ a ∧ a < 0xfffca0 + 144) → (a < Tab.sa p + 8 ∨ Tab.sa p + 32 ≤ a) →
      (a < (s54T nds).lb c + 8 * x ∨ (s54T nds).lb c + 8 * x + 8 ≤ a) →
      (0 < hd1 l.reverse → a < (s54T nds).eb c + 24 * (hd1 l.reverse - 1) + 16 ∨ (s54T nds).eb c + 24 * (hd1 l.reverse - 1) + 24 ≤ a) →
      t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
    intro a ha h0 h2 h3 h4
    apply bOut mo ha
    intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl) | hr
    · dsimp only; omega
    · rw [hs, ← cp] at h2; omega
    · exact h3
    · split_ifs at hr with hz
      · rw [List.mem_singleton.mp hr]; exact h4 hz
      · simp at hr
  have keepC : ∀ a, a < MEMORY_BYTES → ¬ (0xfffca0 + 112 ≤ a ∧ a < 0xfffca0 + 144) → ¬ (S54Own (s54T nds) c a ∧ ¬ (Tab.sa c ≤ a ∧ a < Tab.sa c + 32)) →
      ¬ (Tab.sa p + 8 ≤ a ∧ a < Tab.sa p + 32) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
    intro a ha h0 h1 h2
    refine keepA a ha h0 (by omega) ?_ ?_
    · by_contra k
      exact h1 ⟨Or.inr ⟨hcN, Or.inr (Or.inl ⟨by omega, by have := mA; omega⟩)⟩, by rw [hs]; omega⟩
    · intro hz; by_contra k
      exact h1 ⟨Or.inr ⟨hcN, Or.inl ⟨by omega, by omega⟩⟩, by rw [hs]; omega⟩
  have ownD : ∀ a, S54Own (s54T nds) d a → ¬ (Tab.sa d + 8 ≤ a ∧ a < Tab.sa d + 32) →
      t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ho _ => by
    have sc := s54Own_scr nds (by omega) ho
    refine keepC a sc.2 (fun h => sc.1 (Or.inr (by rw [hF]; exact h))) (fun ⟨hoc, _⟩ => hcd (s54T_sep nds c d a (by omega) (by omega) (by omega) (by omega) hoc ho)) fun k => ?_
    have := s54T_sep nds p d a (by omega) (by omega) (by omega) (by omega) (Or.inl ⟨by omega, by omega⟩) ho
    omega
  have hjL : j ∉ List.range j := by simp
  have hLL : ∀ k ∈ List.range j, k < es.length := fun k hk => by have := List.mem_range.mp hk; omega
  have LN : LnkM 32 ((s54T nds).lb c) ((s54T nds).eb c) m es.length j x l s t := by
    rcases List.eq_nil_or_concat l with hl0 | ⟨l', z, hlz⟩
    · rw [hl0] at bw fz keepA
      have keep : ∀ a, (s54T nds).eb c ≤ a → a < S54_TAB_HI → (a < (s54T nds).lb c + 8 * x ∨ (s54T nds).lb c + 8 * x + 8 ≤ a) →
          t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a h1 h2 h3 =>
        keepA a (by omega) (by omega) (by rw [hs]; omega) h3 (by simp [hd1])
      refine ⟨?_, fun y hy hne => keep _ (by omega) (by omega) (by omega), fun k hk => keep _ (by omega) (by omega) (by omega),
        fun k hk => keep _ (by omega) (by omega) (by omega), fun k hk => ?_⟩
      · rw [bw, if_pos (by rfl), hl0]; congr 1; simp only [List.nil_append, hd1]; ring
      · rw [hl0]; simp only [List.getLast?_nil, reduceCtorEq, ↓reduceIte, Nat.add_zero]
        unfold Sr.lw; rw [keep _ (by omega) (by omega) (by omega)]
    · rw [List.concat_eq_append] at hlz
      have rz : hd1 l.reverse = z + 1 := by rw [hlz, List.reverse_append]; rfl
      rw [rz] at bw fz keepA
      have hz : z < j := lL z (by rw [hlz]; simp)
      rw [if_neg (by omega)] at bw
      have fz := fz (by omega)
      rw [Nat.add_sub_cancel] at fz keepA
      have keep : ∀ a, (s54T nds).eb c ≤ a → a < S54_TAB_HI → (a < (s54T nds).lb c + 8 * x ∨ (s54T nds).lb c + 8 * x + 8 ≤ a) →
          (a < (s54T nds).eb c + 24 * z + 16 ∨ (s54T nds).eb c + 24 * z + 24 ≤ a) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) :=
        fun a h1 h2 h3 h4 => keepA a (by omega) (by omega) (by rw [hs]; omega) h3 (fun _ => h4)
      have hh : hd1 (l ++ [j]) = hd1 l := by rw [hlz]; cases l' <;> rfl
      have z0 : fld 32 s ((s54T nds).eb c) z = 0 := last0 BC (by rw [hlz]; simp)
      refine ⟨?_, fun y hy hne => keep _ (by omega) (by omega) (by omega) (by omega), fun k hk => keep _ (by omega) (by omega) (by omega) (by omega),
        fun k hk => keep _ (by omega) (by omega) (by omega) (by omega), fun k hk => ?_⟩
      · rw [bw, BW, bv_ofNat_toNat_of_lt (by omega), hh]; congr 1; omega
      · rw [hlz, List.getLast?_append, List.getLast?_singleton, Option.some_or]
        by_cases cz : z = k
        · subst cz
          rw [if_pos rfl]; unfold Sr.lw
          rw [fz]
          exact or_fld (Or.inl rfl) (by omega) z0
        · rw [if_neg (fun e => cz (Option.some.inj e)), Nat.add_zero]; unfold Sr.lw
          rw [keep _ (by omega) (by omega) (by omega) (by omega)]
  have S := LnkM.spec (L := List.range j) (by omega) LN (Or.inl rfl) hN.ents (by omega) hj hLL List.nodup_range hjL (hN.nx j hj le_rfl) hN.bk
  have cntc : t.getMem (BitVec.ofNat 64 (Tab.sa c)) = s.getMem (BitVec.ofNat 64 (Tab.sa c)) :=
    keepA _ (by rw [hs]; omega) (by rw [hs]; omega) (by rw [hs, hs]; omega) (by rw [hs]; omega) (fun _ => by rw [hs]; omega)
  have hND := hD.frameW hdN ownD
  refine ⟨t, kst, cyc, hk75, run, pc, ⟨⟨by rw [t8, cp], ?_⟩, by rw [t24, hs, cp], t25⟩, ?_, hND, ?_, ?_, regs, keepC, ?_, ?_, ?_⟩
  · rw [t9, r9, rowc, ← ad8]; exact BitVec.add_sub_cancel _ _
  · refine ⟨cntc.trans hN.cnt, hN.room, by omega, S.1, fun k hk hk' => ?_, ?_⟩
    · rw [S.2.2.2 k hk (by simp; omega)]; exact hN.nx k hk (by omega)
    · rw [List.range_succ]; exact S.2.1
  · rw [hs, ← cp]; exact mP8
  · refine ⟨j, ps, rfl, by rw [hs, ← cp]; exact mP16, by rw [hs, ← cp]; exact mP24, ?_⟩
    have hd' : 2 * p + (st + 1) % 2 = d := hd.symm
    rw [hd']
    refine DC.congr fun k hk => ?_
    have hk' : k < rd := psL k hk
    unfold fld Sr.lw
    rw [ownD _ (Or.inr ⟨hdN, Or.inl ⟨by omega, by have := hD.le; have := hD.room; omega⟩⟩) (by rw [hs]; omega)]
  · intro a ha
    apply mo a
    intro r hr
    have w1 := ha (0x110000, S54_TAB_HI) (by simp)
    have w2 := ha ((s54T nds).F + 112, (s54T nds).F + 144) (by simp)
    dsimp only at w1 w2; rw [hF] at w2
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl) | hr
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; have := mA; omega
    · split_ifs at hr with hz
      · rw [List.mem_singleton.mp hr]; dsimp only; omega
      · simp at hr
  · intro a a1 a2
    have u1 := (s54_ub_ok nds hcN).2.2.2
    have u2 := (s54_lu_ok nds hcN).1 (by omega)
    have u3 := (s54_eb_ok nds hcN).2.2.2
    have u4 := (s54_room_le nds hcN).1
    have u5 := hN.room
    exact keepA a (by omega) (by omega) (by rw [hs]; omega) (by omega) (fun hz => by
      omega)
  · exact fun k hk => S.2.2.1 48 (Or.inr rfl) (by decide) k hk

-- (JB1)

/-! # Join, more loop (ms 100–130): blocks -/

shrincs_block jB0 := symRun {} ((CODE_ms_search.drop 100).take 3) 0x1000#64 3
shrincs_block jB4 := symRun {} ((CODE_ms_search.drop 104).take 1) 0x1000#64 1
shrincs_block jB5 := symRun {} ((CODE_ms_search.drop 105).take 2) 0x1000#64 2
shrincs_block jB7 := symRun {} ((CODE_ms_search.drop 107).take 7) 0x1000#64 7
shrincs_block jB14 := symRun {} ((CODE_ms_search.drop 114).take 3) 0x1000#64 3
shrincs_block jB17 := symRun {} ((CODE_ms_search.drop 117).take 1) 0x1000#64 1
shrincs_block jB18 := symRun {} ((CODE_ms_search.drop 118).take 1) 0x1000#64 1
shrincs_block jB19 := symRun {} ((CODE_ms_search.drop 119).take 3) 0x1000#64 3
shrincs_block jB22 := symRun {} ((CODE_ms_search.drop 122).take 3) 0x1000#64 3
shrincs_block jB26 := symRun {} ((CODE_ms_search.drop 126).take 1) 0x1000#64 1
shrincs_block jB30 := symRun {} ((CODE_ms_search.drop 130).take 1) 0x1000#64 1

theorem jm_b0 (s : MachineState) (hpc : s.pc = ad MB 100) {A : Nat}
    (e5 : s.getReg .x22 + s.getReg .x8 <<< ((5#64 : Word).toNat % 64) = BitVec.ofNat 64 A)
    (ok : safeAccessValid (BitVec.ofNat 64 A) 8 = true) :
    ∃ t, LzBlk 3 103 [.x5, .x24, .x25] s t ∧ t.getReg .x24 = BitVec.ofNat 64 A ∧
      t.getReg .x25 = s.getMem (BitVec.ofNat 64 A) := by
  refine ⟨_, ⟨symRun_safe_reloc jB0 rfl (CodeAt.sub codeAt_ms_search 100 3 (by decide)) s hpc (by
    simp only [Result.obligsSafe, jB0.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, e5, BitVec.add_zero]
    exact ok), ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩, ?_, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [jB0.res, E.eval]; exact bv_reloc_off MB _ _ _ rfl
  · simp only [SymState.toState_getReg, jB0.res, RegFile.get, E.eval, BinOp.eval, e5]
  · simp only [SymState.toState_getReg, jB0.res, RegFile.get, E.eval, BinOp.eval, e5, BitVec.add_zero]

theorem jm_b4 (s : MachineState) (hpc : s.pc = ad MB 104) :
    ∃ t, LzBlk 1 (if ¬ (s.getReg .x25).toNat < (s.getReg .x5).toNat then 131 else 105) [] s t := by
  refine ⟨_, ⟨symRun_safe_reloc jB4 rfl (CodeAt.sub codeAt_ms_search 104 1 (by decide)) s hpc (by trivial), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩⟩
  rw [SymState.toState_pc]; dsimp only [jB4.res, E.eval, BinOp.eval, CmpOp.eval]; exact pcT (cV _ _) rfl rfl

theorem jm_b5 (s : MachineState) (hpc : s.pc = ad MB 105) (hv : safeAccessValid (s.getReg .x24 + 24#64) 8 = true) :
    ∃ t, LzBlk 2 (if s.getMem (s.getReg .x24 + 24#64) = 0#64 then 107 else 127) [.x7] s t := by
  refine ⟨_, ⟨symRun_safe_reloc jB5 rfl (CodeAt.sub codeAt_ms_search 105 2 (by decide)) s hpc (by
    simp only [Result.obligsSafe, jB5.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval]; exact hv), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩⟩
  rw [SymState.toState_pc]; dsimp only [jB5.res, E.eval, BinOp.eval, CmpOp.eval]; exact pcF (cN _ _) rfl rfl

theorem jm_b7 (s : MachineState) (hpc : s.pc = ad MB 107) {B : Nat}
    (e6 : s.getReg .x22 + s.getReg .x8 <<< ((6#64 : Word).toNat % 64) = BitVec.ofNat 64 B)
    (o8 : safeAccessValid (s.getReg .x24 + 8#64) 8 = true)
    (oB8 : safeAccessValid (BitVec.ofNat 64 B + 8#64) 8 = true) (oB40 : safeAccessValid (BitVec.ofNat 64 B + 40#64) 8 = true) :
    ∃ t, LzBlk 7 (if ¬ (s.getMem (s.getReg .x24 + 8#64)).toNat <
        (s.getMem (BitVec.ofNat 64 B + 8#64) + s.getMem (BitVec.ofNat 64 B + 40#64)).toNat then 131 else 114)
      [.x5, .x6, .x7, .x28, .x29] s t ∧
      t.getReg .x5 = s.getMem (s.getReg .x24 + 8#64) ∧ t.getReg .x7 = s.getMem (BitVec.ofNat 64 B + 8#64) ∧
      t.getReg .x28 = s.getMem (BitVec.ofNat 64 B + 40#64) := by
  refine ⟨_, ⟨symRun_safe_reloc jB7 rfl (CodeAt.sub codeAt_ms_search 107 7 (by decide)) s hpc (by
    simp only [Result.obligsSafe, jB7.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, e6]
    exact ⟨oB40, oB8, o8⟩), ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [jB7.res, E.eval, BinOp.eval, CmpOp.eval]; simp only [e6]; exact pcT (cV _ _) rfl rfl
  · simp only [SymState.toState_getReg, jB7.res, RegFile.get, E.eval, BinOp.eval]
  · simp only [SymState.toState_getReg, jB7.res, RegFile.get, E.eval, BinOp.eval, e6]
  · simp only [SymState.toState_getReg, jB7.res, RegFile.get, E.eval, BinOp.eval, e6]

theorem jm_b14 (s : MachineState) (hpc : s.pc = ad MB 114) :
    ∃ t, LzBlk 3 (if s.getReg .x5 &&& 1#64 = 0#64 then 118 else 117) [.x6, .x10] s t ∧
      t.getReg .x10 = s.getReg .x5 >>> ((1#64 : Word).toNat % 64) ∧ t.getReg .x6 = s.getReg .x5 &&& 1#64 := by
  refine ⟨_, ⟨symRun_safe_reloc jB14 rfl (CodeAt.sub codeAt_ms_search 114 3 (by decide)) s hpc (by trivial), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩, ?_, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [jB14.res, E.eval, BinOp.eval, CmpOp.eval]; exact pcT (cE _ _) rfl rfl
  · simp only [SymState.toState_getReg, jB14.res, RegFile.get, E.eval, BinOp.eval]
  · simp only [SymState.toState_getReg, jB14.res, RegFile.get, E.eval, BinOp.eval]

theorem jm_b17 (s : MachineState) (hpc : s.pc = ad MB 117) :
    ∃ t, LzBlk 1 118 [.x7] s t ∧ t.getReg .x7 = s.getReg .x28 := by
  refine ⟨_, ⟨symRun_safe_reloc jB17 rfl (CodeAt.sub codeAt_ms_search 117 1 (by decide)) s hpc (by trivial), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [jB17.res, E.eval]; exact bv_reloc_off MB _ _ _ rfl
  · simp only [SymState.toState_getReg, jB17.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]

theorem jm_b18 (s : MachineState) (hpc : s.pc = ad MB 118) :
    ∃ t, LzBlk 1 (if (s.getReg .x10).toNat < (s.getReg .x7).toNat then 122 else 119) [] s t := by
  refine ⟨_, ⟨symRun_safe_reloc jB18 rfl (CodeAt.sub codeAt_ms_search 118 1 (by decide)) s hpc (by trivial), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩⟩
  rw [SymState.toState_pc]; dsimp only [jB18.res, E.eval, BinOp.eval, CmpOp.eval]; exact pcT (cU _ _) rfl rfl

theorem jm_b19 (s : MachineState) (hpc : s.pc = ad MB 119) (hv : safeAccessValid (s.getReg .x24 + 8#64) 8 = true) :
    ∃ t, SafeSteps s54KgImage s 3 3 t ∧ t.pc = ad MB 100 ∧ RegsPreserved [.x5] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x24 + 8#64 then s.getReg .x5 + 1#64 else s.getMem a := by
  refine ⟨_, symRun_safe_reloc jB19 rfl (CodeAt.sub codeAt_ms_search 119 3 (by decide)) s hpc ?_, ?_,
    SymState.regsPreserved rfl s _, fun a => ?_⟩
  · simp only [Result.obligsSafe, jB19.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval]; exact hv
  · rw [SymState.toState_pc]; dsimp only [jB19.res, E.eval]; exact bv_reloc_off MB _ _ _ rfl
  · simp only [SymState.toState_getMem, jB19.res, memEval, Addr.eval, E.eval, BinOp.eval]
    by_cases h : a = s.getReg .x24 + 8#64 <;> simp [h]

theorem jm_b22 (s : MachineState) (hpc : s.pc = ad MB 122) :
    ∃ t, LzBlk 3 125 [.x8, .x9] s t ∧ t.getReg .x8 = s.getReg .x8 <<< ((1#64 : Word).toNat % 64) + s.getReg .x6 ∧
      t.getReg .x9 = s.getReg .x9 + 64#64 := by
  refine ⟨_, ⟨symRun_safe_reloc jB22 rfl (CodeAt.sub codeAt_ms_search 122 3 (by decide)) s hpc (by trivial), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩, ?_, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [jB22.res, E.eval]; exact bv_reloc_off MB _ _ _ rfl
  · simp only [SymState.toState_getReg, jB22.res, RegFile.get, E.eval, BinOp.eval]
  · simp only [SymState.toState_getReg, jB22.res, RegFile.get, E.eval, BinOp.eval]

theorem jm_b26 (s : MachineState) (hpc : s.pc = ad MB 126) : ∃ t, LzBlk 1 100 [] s t := by
  refine ⟨_, ⟨symRun_safe_reloc jB26 rfl (CodeAt.sub codeAt_ms_search 126 1 (by decide)) s hpc (by trivial), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩⟩
  rw [SymState.toState_pc]; dsimp only [jB26.res, E.eval]; exact bv_reloc_off MB _ _ _ rfl

theorem jm_b30 (s : MachineState) (hpc : s.pc = ad MB 130) : ∃ t, LzBlk 1 100 [] s t := by
  refine ⟨_, ⟨symRun_safe_reloc jB30 rfl (CodeAt.sub codeAt_ms_search 130 1 (by decide)) s hpc (by trivial), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩⟩
  rw [SymState.toState_pc]; dsimp only [jB30.res, E.eval]; exact bv_reloc_off MB _ _ _ rfl

-- (JP1)

theorem jm_pload {nds : List (List Node)} {s : MachineState} (hpc : s.pc = ad MB 127) (hE : SEnv nds s)
    {i st n : Nat} {p : Nat × Nat} {q : List (Nat × Nat)} (h1 : 1 ≤ i) (h2 : i < 412) (hA : AtS (s54T nds) s i n)
    (hst : s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st) (hst64 : st < 2 ^ 64)
    (hW : WaitAt (s54T nds) s i st (p :: q)) (hp1 : p.1 < 2 ^ 16) (hp2 : p.2 < 2 ^ 16) :
    ∃ t k, k ≤ 13 ∧ SafeSteps s54KgImage s k k t ∧ t.pc = ad MB 128 ∧
      t.getReg .x10 = BitVec.ofNat 64 p.1 ∧ t.getReg .x11 = BitVec.ofNat 64 p.2 ∧
      RegsPreserved [.x1, .x5, .x6, .x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hV : VM_LO = 0xf80000 := rfl
  have hs : Tab.sa i = 0x110000 + 32 * i := rfl
  obtain ⟨e, j, ps, hp, hq, w16, w24, -, -⟩ := hW.cons
  obtain ⟨s1, run1, pc1, ra1, rg1, m1⟩ := bcall (k := 127) (w := 0x718000ef#32) (off := 1816#21) (tgt := S54_PC_ms_pair)
    (by decide) (by decide) rfl (by decide) s hpc
  have x24 : s1.getReg .x24 = BitVec.ofNat 64 (Tab.sa i) := (rg1 _ (by decide)).trans hA.2.1
  have ok : ∀ k, k < 32 → k % 8 = 0 → safeAccessValid (s1.getReg .x24 + BitVec.ofNat 64 k) 8 = true := fun k hk h8 => by
    rw [x24, ad8]; exact ok_lo (by rw [hs]; omega) (by rw [hs]; omega)
  obtain ⟨s2, k2, hk2, run2, pc2, ⟨v10, v11⟩, rg2, m2⟩ := s54_ms_pair_safe s1 pc1 (ok 8 (by omega) rfl) (ok 16 (by omega) rfl) (ok 24 (by omega) rfl)
  rw [ra1] at pc2
  obtain ⟨s3, ⟨run3, pc3, rg3, m3⟩⟩ : ∃ t, LzBlk 0 128 [] s2 t := ⟨s2, ⟨SafeSteps.refl _, pc2, fun _ _ => rfl, fun _ => rfl⟩⟩
  have x8 : s2.getReg .x8 = BitVec.ofNat 64 i := (rg2 _ (by decide)).trans ((rg1 _ (by decide)).trans hA.1.1)
  have g8 : s1.getMem (s1.getReg .x24 + 8#64) = BitVec.ofNat 64 st := by rw [x24, ad8, m1]; exact hst
  have g16 : s1.getMem (s1.getReg .x24 + 16#64) = BitVec.ofNat 64 e := by rw [x24, ad8, m1]; exact w16
  have g24 : s1.getMem (s1.getReg .x24 + 24#64) = BitVec.ofNat 64 (j + 1) := by rw [x24, ad8, m1]; exact w24
  rw [g8, g16, g24] at v10 v11
  have hj : j < 2 ^ 16 := by split_ifs at hp <;> (rw [hp] at hp1 hp2; dsimp only at hp1 hp2; omega)
  rw [lz_dec_val (by omega)] at v10 v11
  refine ⟨s3, 1 + k2 + 0, by omega, (run1.trans run2).trans run3, pc3, ?_, ?_,
    (rg1.trans rg2 (by decide) (by decide)).trans rg3 (fun _ h => h) (by decide), fun a => (m3 a).trans ((m2 a).trans (m1 a))⟩
  · rw [rg3 _ (by decide), v10]
    by_cases c : st % 2 = 1
    · rw [if_pos c] at hp; rw [hp, if_pos (fun h => by have := (and1_iff st hst64).mp h; omega)]
    · rw [if_neg c] at hp; rw [hp, if_neg (fun h => h ((and1_iff st hst64).mpr (by omega)))]
  · rw [rg3 _ (by decide), v11]
    by_cases c : st % 2 = 1
    · rw [if_pos c] at hp; rw [hp, if_pos (fun h => by have := (and1_iff st hst64).mp h; omega)]
    · rw [if_neg c] at hp; rw [hp, if_neg (fun h => h ((and1_iff st hst64).mpr (by omega)))]

theorem jm_pairH {nds : List (List Node)} {c : Ctx} (plain : Signer.Plain c) {s : MachineState} (hpc : s.pc = ad MB 127)
    (hE : SEnv nds s) {i st n k x : Nat} {p : Nat × Nat} {q : List (Nat × Nat)} {l r : PSt} (h1 : 2 ≤ i) (h2 : i < 412)
    (hA : AtS (s54T nds) s i n) (hq : IsAsk (c.ask k x 0) ((s54T nds).hdJ i) (s54T nds).x2)
    (hst : s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st) (hst64 : st < 2 ^ 64)
    (hW : WaitAt (s54T nds) s i st (p :: q))
    (hl : EntsAt s ((s54T nds).eb (2 * i)) l.es) (hr : EntsAt s ((s54T nds).eb (2 * i + 1)) r.es)
    (ll : l.es.length ≤ (s54T nds).room (2 * i)) (lr : r.es.length ≤ (s54T nds).room (2 * i + 1))
    (p1 : p.1 < l.es.length) (p2 : p.2 < r.es.length) :
    AmtS s (askP c k x l r p) 80 fun t e _ m => m = 1 ∧ t.pc = ad MB 129 ∧ SEnv nds t ∧ AtS (s54T nds) t i n ∧
      Z.ERegs t e ∧ e.li = p.1 ∧ e.ri = p.2 ∧ WaitAt (s54T nds) t i st q ∧
      LzSame nds (fun a => Tab.sa i + 24 ≤ a ∧ a < Tab.sa i + 32) s t ∧ LzKeep nds s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hV : VM_LO = 0xf80000 := rfl
  have hVH : VM_HI = 0xfc0000 := rfl
  have hEH : S54_ENT_HI = 0x58c000 := rfl
  have hTH : S54_TAB_HI = 0xddf000 := rfl
  have hSP : S54_SP_F = 0xfffca0 := rfl
  have hs : Tab.sa i = 0x110000 + 32 * i := rfl
  have hF : (s54T nds).F = 0xfffca0 := rfl
  have nl : (s54T nds).Nd (2 * i) := ⟨by omega, by change 2 * i < 2 * 412; omega⟩
  have nr : (s54T nds).Nd (2 * i + 1) := ⟨by omega, by change 2 * i + 1 < 2 * 412; omega⟩
  obtain ⟨ebl1, el8, el0, elB⟩ := s54_eb_ok nds nl
  obtain ⟨ebr1, er8, er0, erB⟩ := s54_eb_ok nds nr
  have lg := log2_kid54 (i := i) (e := 0) (by omega) (by omega)
  have lg' := log2_kid54 (i := i) (e := 1) (by omega) (by omega)
  rw [Nat.add_zero] at lg
  have rml := (s54_room_le nds nl).1
  have rmr := (s54_room_le nds nr).1
  have lgi : i.log2 < 9 := by
    have := (Nat.log2_lt (by omega)).mpr (show i < 2 ^ 9 by omega); omega
  rw [lg, w_ne6 nds (by omega), w_ne6 nds (by omega)] at ebl1
  rw [lg', w_ne6 nds (by omega), w_ne6 nds (by omega)] at ebr1
  -- the pair in a0 a1, then `jal ms_next_pair`
  obtain ⟨s1, k1, hk1, run1, pc1, x10, x11, rg1, m1⟩ := jm_pload hpc hE (by omega) h2 hA hst hst64 hW (by omega) (by omega)
  obtain ⟨s2, run2, pc2, ra2, rg2, m2⟩ := bcall (k := 128) (w := 0x73c000ef#32) (off := 1852#21) (tgt := S54_PC_ms_next_pair)
    (by decide) (by decide) rfl (by decide) s1 pc1
  have rk : ∀ r, r ∉ [Reg.x1, .x5, .x6, .x10, .x11] → s2.getReg r = s.getReg r := fun r hr =>
    (rg2 r (fun h => hr (by simp only [List.mem_singleton] at h; subst h; decide))).trans (rg1 r hr)
  have M2 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  obtain ⟨kind, layer, w, i1, i2, stp, hhd, hw1, hqq⟩ := hq
  have w0 : BitVec.ofNat 64 w = 0#64 := hw1.symm.trans rfl
  have x8 : s2.getReg .x8 = BitVec.ofNat 64 i := (rk _ (by decide)).trans hA.1.1
  have x9 : s2.getReg .x9 = BitVec.ofNat 64 ((s54T nds).row i) := (rk _ (by decide)).trans hA.1.2
  have x24 : s2.getReg .x24 = BitVec.ofNat 64 (Tab.sa i) := (rk _ (by decide)).trans hA.2.1
  have rowv : (s54T nds).row i = 0xfffd30 + 64 * i.log2 := rfl
  have rowk : (s54T nds).row (2 * i) = (s54T nds).row i + 64 := by
    show 0xfffd30 + 64 * (2 * i).log2 = _; rw [lg, rowv]; ring
  have Wk : ∀ j, j < 8 → s2.getMem (s2.getReg .x9 + BitVec.ofNat 64 (64 + 8 * j)) = s54W (i.log2 + 1) j := fun j hj => by
    rw [x9, ad8, M2, ← Nat.add_assoc, ← rowk, rowW54 hE (by omega) (by omega) hj, lg]
  have W0 := Wk 0 (by omega)
  have W1 := Wk 1 (by omega)
  have W6 : s2.getMem (s2.getReg .x9 + 48#64) = s54W i.log2 6 := by
    rw [x9, show (48#64 : Word) = BitVec.ofNat 64 (8 * 6) from rfl, ad8, M2, rowW54 hE (by omega) (by omega) (by omega)]
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at W0 W1
  obtain ⟨⟨L0, L1, LH⟩, -⟩ := hl p.1 p1
  obtain ⟨⟨R0, R1, RH⟩, -⟩ := hr p.2 p2
  have hebL : ((s2.getReg .x8 <<< 1) * s2.getMem (s2.getReg .x9 + 72#64) + s2.getMem (s2.getReg .x9 + 64#64)) +
      BitVec.ofNat 64 p.1 * 24#64 = BitVec.ofNat 64 ((s54T nds).eb (2 * i) + 24 * p.1) := by
    rw [x8, lz_shl1 i (by omega), W0, W1, BitVec.mul_comm, ebl1, ← ad8, BitVec.mul_comm, ← BitVec.ofNat_mul]
  have hebR : ((s2.getReg .x8 <<< 1) * s2.getMem (s2.getReg .x9 + 72#64) + s2.getMem (s2.getReg .x9 + 64#64)) +
      BitVec.ofNat 64 p.2 * 24#64 + s2.getMem (s2.getReg .x9 + 72#64) = BitVec.ofNat 64 ((s54T nds).eb (2 * i + 1) + 24 * p.2) := by
    rw [x8, lz_shl1 i (by omega), W0, W1, ← ad8, ← ebr1, ← ad8 (2 * i) 1, BitVec.mul_add, BitVec.mul_one,
      show BitVec.ofNat 64 (24 * p.2) = BitVec.ofNat 64 p.2 * 24#64 by rw [Nat.mul_comm, BitVec.ofNat_mul]]
    ac_rfl
  have hsp := hE.sp
  rw [← rk _ (by decide)] at hsp
  have okh : ∀ j, j < 10 → safeAccessValid (s2.getReg .x9 + BitVec.ofNat 64 (8 * j)) 8 = true := fun j hj => by
    rw [x9, ad8, rowv]; exact ok_hi (by omega) (by omega) (by omega)
  have H := s54_ms_next_pair_safe s2 pc2 kind layer i1 i2 stp (l.at' p.1) (r.at' p.2) p.1 p.2
    ((s54T nds).eb (2 * i) + 24 * p.1) ((s54T nds).eb (2 * i + 1) + 24 * p.2)
    ((rk _ (by decide)).trans hE.gp) ((rk _ (by decide)).trans hE.s2) ((M2 _).trans hE.z8) ((M2 _).trans hE.z48) ((M2 _).trans hE.z56)
    LH RH ((rg2 _ (by decide)).trans x10) ((rg2 _ (by decide)).trans x11) (by omega) (by omega)
    (by rw [hsp, tn (by omega)]; omega) (by rw [hsp, tn (by omega)]; omega) (by rw [hsp, tn (by omega)]; omega)
    (okh 6 (by omega)) (okh 8 (by omega)) (okh 9 (by omega))
    (fun j hj => by
      rw [x9, hsp, ad8, ad8, ad8, ad8, rowv]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      exact ⟨ne' (by omega) (by omega) (by omega), ne' (by omega) (by omega) (by omega), ne' (by omega) (by omega) (by omega)⟩)
    hebL hebR (by omega) (by omega) (by omega) (by omega)
    (by rw [x24, tn (by omega), hs]; omega) (by rw [x24, tn (by omega), hs]; omega) (by rw [x24, tn (by omega), hs]; omega)
    (by rw [x9, x24, ad8, ad8, rowv, hs]; exact ne' (by omega) (by omega) (by omega))
    (by rw [x24, ad8, hs]; exact ⟨ne' (by omega) (by omega) (by omega), ne' (by omega) (by omega) (by omega)⟩)
    (by rw [x24, ad8, hs]; exact ⟨ne' (by omega) (by omega) (by omega), ne' (by omega) (by omega) (by omega)⟩)
    ((M2 _).trans L0) ((M2 _).trans L1) ((M2 _).trans R0) ((M2 _).trans R1)
    (by rw [x8, W6, ← lz_w6 nds (by omega)]; exact hhd)
  dsimp only at H
  obtain ⟨e0, j0, ps, hp, hqs, w16, w24, fj, cj⟩ := hW.cons
  have g8 : s2.getMem (s2.getReg .x24 + 8#64) = BitVec.ofNat 64 st := by rw [x24, ad8, M2]; exact hst
  have hodd : ((s2.getMem (s2.getReg .x24 + 8#64) &&& 1#64) ≠ 0#64) ↔ st % 2 = 1 := by
    rw [g8]; constructor
    · intro h; by_contra h'; exact h ((and1_iff st hst64).mpr (by omega))
    · intro h h'; have := (and1_iff st hst64).mp h'; omega
  have hnx : ∀ v : Word, v = BitVec.ofNat 64 ((s2.getMem (BitVec.ofNat 64 ((if (s2.getMem (s2.getReg .x24 + 8#64) &&& 1#64) ≠ 0#64
      then (s54T nds).eb (2 * i + 1) + 24 * p.2 else (s54T nds).eb (2 * i) + 24 * p.1) + 16))).toNat / 2 ^ 32 % 2 ^ 16) →
      v = BitVec.ofNat 64 (hd1 ps) := by
    intro v hv
    rw [hv, ← fj]
    by_cases cc : st % 2 = 1
    · rw [if_pos (hodd.mpr cc)]; rw [if_pos cc] at hp; rw [hp]; rw [cc]; unfold fld Sr.lw; rw [M2]
    · rw [if_neg (fun h => cc (hodd.mp h))]; rw [if_neg cc] at hp; rw [hp, show st % 2 = 0 by omega]
      unfold fld Sr.lw; rw [M2]; rfl
  have pl : ∀ k i a, c.finish k i a = pure (merkleNodeOf a, 0) := plain
  have hask : askP c k x l r p = hQuery (wireCircuit 1 le_rfl kind layer 0 i1 i2 stp [l.at' p.1, r.at' p.2]) >>=
      fun a => pure (⟨merkleNodeOf a, p.1, p.2, 0⟩ : PEnt) := by
    simp only [askP, pl, pure_bind, hqq, lz_wc0 w0]
  rw [hask]
  have H' := AmtS.of_run (k1 := 60) (n := 1) (Q := fun t a _ bl => bl = 1 ∧ t.pc = ad MB 129 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧ t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧
      t.getReg .x12 = BitVec.ofNat 64 (p.1 + p.2 * 2 ^ 16) ∧
      t.getMem (BitVec.ofNat 64 (Tab.sa i + 24)) = BitVec.ofNat 64 (hd1 ps) ∧
      t.getMem 0x1008#64 = 0#64 ∧ t.getMem 0x1030#64 = 0#64 ∧ t.getMem 0x1038#64 = 0#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x15, .x16, .x28, .x29] s2 t ∧
      MemEqOutside [(0xfffca0 + 120, 0xfffca0 + 144), (Tab.sa i + 24, Tab.sa i + 32),
        (0x1000, 0x1008), (0x1010, 0x1030), (0x1040, 0x1060)] s2 t) H le_rfl
    (fun t a c ⟨h1, h2, h3, h4, h5, z1, z2, z3, h9, h10, _, _, hb, _⟩ _ => by
      rw [hsp, x24, tn (by omega), tn (by omega)] at h10
      have h5' := hnx _ h5
      rw [x24, ad8] at h5'
      exact ⟨hb, rfl, by rw [h1, ra2], h2, h3, h4, h5', z1, z2, z3, h9, h10⟩)
  refine (AmtS.steps (k1 := 14) (K := 66) (run1.trans run2) (by omega) (AmtS.bind H' (by omega) ?_)).mono (by omega)
    fun _ _ _ _ _ h => h
  rintro s3 a k3 n3 hk3 ⟨hb3, pc3, v10, v11, v12, v24, z1, z2, z3, g3, o3⟩
  obtain ⟨s4, ⟨run4, pc4, rg4, m4⟩⟩ : ∃ t, LzBlk 0 129 [] s3 t := ⟨s3, ⟨SafeSteps.refl _, pc3, fun _ _ => rfl, fun _ => rfl⟩⟩
  refine (AmtS.steps (k1 := 1) (K := 0) run4 (by omega) (AmtS.pure ?_)).mono (by omega) fun _ _ _ _ _ h => h
  have O : ∀ a : Word, (a.toNat < 0xfffca0 + 120 ∨ 0xfffca0 + 144 ≤ a.toNat) → (a.toNat < Tab.sa i + 24 ∨ Tab.sa i + 32 ≤ a.toNat) →
      (a.toNat < 0x1000 ∨ 0x1060 ≤ a.toNat) → s4.getMem a = s.getMem a := fun a h1 h2 h3 => by
    rw [m4, o3 a (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega), M2]
  have On : ∀ a, a < MEMORY_BYTES → (a < 0xfffca0 + 120 ∨ 0xfffca0 + 144 ≤ a) → (a < Tab.sa i + 24 ∨ Tab.sa i + 32 ≤ a) →
      (a < 0x1000 ∨ 0x1060 ≤ a) → s4.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h1 h2 h3 =>
    O _ (by rw [tn ha.le]; exact h1) (by rw [tn ha.le]; exact h2) (by rw [tn ha.le]; exact h3)
  have R4 : ∀ r, r ∉ [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x15, .x16, .x28, .x29] → s4.getReg r = s.getReg r :=
    fun r hr => by
      rw [rg4 r (by simp), g3 r (lz_nm (l' := [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x15, .x16, .x28, .x29]) (by decide) hr),
        rk r (lz_nm (l' := [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x15, .x16, .x28, .x29]) (by decide) hr)]
  refine ⟨by omega, pc4, ?_, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact SEnv.frameN hE (fun r hr => R4 r (by revert hr r; decide))
      (fun a ha h => On a ha (by omega) (by rw [hs]; omega) (by omega)) (by rw [m4]; exact z1) (by rw [m4]; exact z2) (by rw [m4]; exact z3)
  · exact ⟨⟨(R4 _ (by decide)).trans hA.1.1, (R4 _ (by decide)).trans hA.1.2⟩, (R4 _ (by decide)).trans hA.2.1, (R4 _ (by decide)).trans hA.2.2⟩
  · refine ⟨(rg4 _ (by decide)).trans v10, (rg4 _ (by decide)).trans v11, merkle_hiBit_zero (inMerkle_merkleNodeOf a), ?_,
      by dsimp only; omega, by dsimp only; omega⟩
    rw [rg4 _ (by decide), v12, Nat.mul_comm]
  · refine ⟨e0, ps, hqs, (On _ (by rw [hs]; omega) (by omega) (by omega) (by omega)).trans w16, by rw [m4]; exact v24, ?_⟩
    refine cj.congr fun k hk => ?_
    have := chain_lt16 (by have : fld 32 s ((s54T nds).eb (2 * i + st % 2)) j0 < 2 ^ 16 := Nat.mod_lt _ (by decide); rw [fj] at this; omega) cj k hk
    have e2 : (s54T nds).eb (2 * i + st % 2) ≥ 0x190000 ∧ (s54T nds).eb (2 * i + st % 2) + 24 * 2 ^ 16 ≤ S54_TAB_HI := by
      rcases Nat.mod_two_eq_zero_or_one st with h | h <;> simp only [h, Nat.add_zero] <;> constructor <;> omega
    unfold fld Sr.lw
    rw [On _ (by omega) (by omega) (by rw [hs]; omega) (by omega)]
  · intro a ha h0 hnz hA'
    unfold Scr at h0; rw [hF] at h0
    exact On a ha (by omega) (by omega) (by omega)
  · exact fun r hr => R4 r fun h => hr ((by decide : ∀ x ∈ [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x15, .x16, .x28, .x29], x ∈ allClob) r h)
  · intro a ha
    have a0 := ha (0x1000, 0x1060) (by simp)
    have a1 := ha (0x110000, S54_TAB_HI) (by simp)
    have a2 := ha ((s54T nds).F + 112, (s54T nds).F + 144) (by simp)
    dsimp only at a0 a1 a2; rw [hF] at a2
    exact O a (by omega) (by rw [hs]; omega) (by omega)

-- (JM1)

theorem jm_capv (nds : List (List Node)) {i : Nat} (h2 : 1 ≤ i) (hi : i < 412) :
    (if i < 206 then s54W i.log2 2 else 13#64).toNat = (s54T nds).cap i := by
  show _ = s54Cap i
  unfold s54Cap
  by_cases c : i < 206
  · rw [if_pos c, if_neg (by omega)]; rfl
  · rw [if_neg c]
    by_cases c' : i < 256
    · rw [if_pos ⟨by omega, c'⟩]; rfl
    · rw [if_neg (by omega)]
      have : i.log2 = 8 := (Nat.log2_eq_iff (by omega)).2 ⟨by omega, by omega⟩
      rw [this, lz_s54N82]; rfl

theorem jm_capB {nds : List (List Node)} {s : MachineState} (hpc : s.pc = ad MB 103) (hE : SEnv nds s) {i n : Nat}
    (h2 : 1 ≤ i) (hi : i < 412) (hA : AtS (s54T nds) s i n) (hn : n < 2 ^ 64) :
    ∃ t k, k ≤ 6 ∧ SafeSteps s54KgImage s k k t ∧ t.pc = ad MB (if (s54T nds).cap i ≤ n then 131 else 105) ∧
      SEnv nds t ∧ AtS (s54T nds) t i n ∧ RegsPreserved [.x1, .x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hVH : VM_HI = 0xfc0000 := rfl
  obtain ⟨s1, run1, pc1, ra1, rg1, m1⟩ := bcall (k := 103) (w := 0x3fc000ef#32) (off := 1020#21) (tgt := S54_PC_ms_fix_cap)
    (by decide) (by decide) rfl (by decide) s hpc
  have rowv : (s54T nds).row i = 0xfffd30 + 64 * i.log2 := rfl
  have lgi : i.log2 < 9 := by
    have := (Nat.log2_lt (by omega)).mpr (show i < 2 ^ 9 by omega); omega
  have x9 : s1.getReg .x9 = BitVec.ofNat 64 ((s54T nds).row i) := (rg1 _ (by decide)).trans hA.1.2
  obtain ⟨s2, k2, hk2, run2, pc2, x5, rg2, m2⟩ := s54_ms_fix_cap_safe s1 pc1 i (by omega) ((rg1 _ (by decide)).trans hA.1.1)
    ((rg1 _ (by decide)).trans hE.s7) (fun _ => by rw [x9, ad8, rowv]; exact ok_hi (by omega) (by omega) (by omega))
  rw [ra1] at pc2
  obtain ⟨s3, ⟨run3, pc3, rg3, m3⟩⟩ := jm_b4 s2 pc2
  have w2 : s1.getMem (s1.getReg .x9 + 16#64) = s54W i.log2 2 := by
    rw [x9, show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl, ad8, m1, rowW54 hE (by omega) (by omega) (by omega)]
  rw [w2] at x5
  have e : (if ¬ (s2.getReg .x25).toNat < (s2.getReg .x5).toNat then 131 else 105) = (if (s54T nds).cap i ≤ n then 131 else 105) := by
    rw [x5, jm_capv nds h2 hi, rg2 _ (by decide), rg1 _ (by decide), hA.2.2, bv_ofNat_toNat_of_lt hn]
    by_cases c : (s54T nds).cap i ≤ n
    · rw [if_pos (by omega), if_pos c]
    · rw [if_neg (by omega), if_neg c]
  rw [e] at pc3
  have rg : RegsPreserved [.x1, .x5] s s3 := (rg1.trans rg2 (by decide) (by decide)).trans rg3 (fun _ h => h) (by decide)
  have mm : ∀ a, s3.getMem a = s.getMem a := fun a => (m3 a).trans ((m2 a).trans (m1 a))
  exact ⟨s3, 1 + k2 + 1, by omega, (run1.trans run2).trans run3, pc3, hE.keepC rg (by decide) mm,
    ⟨⟨(rg _ (by decide)).trans hA.1.1, (rg _ (by decide)).trans hA.1.2⟩, (rg _ (by decide)).trans hA.2.1, (rg _ (by decide)).trans hA.2.2⟩,
    rg, mm⟩

theorem jm_btc (nds : List (List Node)) {p r : Nat} (h1 : 1 ≤ p) (h2 : p < 412) (hr : r < 2) :
    (s54T nds).bt (2 * p + r) = (s54T nds).bt (2 * p) := by
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · rfl
  · have hx : (2 * p) ^^^ 1 = 2 * p + 1 := by
      have a1 : (2 * p ^^^ 1) / 2 = (2 * p) / 2 := by rw [Nat.xor_div_two]; simp
      have a2 : (2 * p ^^^ 1) % 2 = (2 * p + 1) % 2 := Nat.xor_mod_two_eq
      omega
    have := (s54_mod_ok nds (i := 2 * p) ⟨by omega, by change _ < 2 * 412; omega⟩).2.2.1
    rw [hx] at this; exact this

theorem jm_getD_take {es : List PEnt} {n j : Nat} (h : j < n) : (es.take n).getD j default = es.getD j default := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos h]

theorem jm_inRes_take {β n m x : Nat} {es : List PEnt} (h : m ≤ n) :
    inResidue β (es.take n) (List.range m) x = inResidue β es (List.range m) x :=
  List.filter_congr fun j hj => by rw [jm_getD_take (by have := List.mem_range.mp hj; omega)]

/-- The partners that `ms_read` finds, as `newP` over the cut lists. -/
theorem jm_newP_read {β nl nr st : Nat} {X Y : List PEnt} (hl : nl ≤ X.length) (hr : nr ≤ Y.length)
    (h : st / 2 < if st % 2 = 0 then nl else nr) :
    newP β (X.take nl) (Y.take nr) st = (inResidue β (if st % 2 = 0 then Y else X)
      (List.range (if st % 2 = 0 then min (st / 2) nr else min (st / 2 + 1) nl))
      (((if st % 2 = 0 then X else Y).getD (st / 2) default).v.toNat % β)).map
        fun k => if st % 2 = 0 then (st / 2, k) else (k, st / 2) := by
  have a1 : (X.take nl).length = nl := by rw [List.length_take]; omega
  have a2 : (Y.take nr).length = nr := by rw [List.length_take]; omega
  by_cases c : st % 2 = 0
  · simp only [if_pos c] at h
    rw [newP_eq _ _ _ _ (by rw [if_pos c]; omega)]
    simp only [if_pos c, a2]
    rw [jm_getD_take h, jm_inRes_take (by omega)]
  · simp only [if_neg c] at h
    rw [newP_eq _ _ _ _ (by rw [if_neg c]; omega)]
    simp only [if_neg c, a1]
    rw [jm_getD_take h, jm_inRes_take (by omega)]

theorem jm_newP_skip {β nl nr st : Nat} {X Y : List PEnt} (h : ¬ st / 2 < if st % 2 = 0 then nl else nr) :
    newP β (X.take nl) (Y.take nr) st = [] := by
  unfold newP
  by_cases c : st % 2 = 0
  · simp only [if_pos c] at h ⊢
    rw [List.getElem?_eq_none (by rw [List.length_take]; omega)]
  · simp only [if_neg c] at h ⊢
    rw [List.getElem?_eq_none (by rw [List.length_take]; omega)]

-- (JM2)

/-! # Join, more loop: the head (ms 100–106) -/

theorem jm_head {nds : List (List Node)} {s : MachineState} (hpc : s.pc = ad MB 100) (hE : SEnv nds s) {i n hd : Nat}
    (h1 : 1 ≤ i) (hi : i < 412) (hA : AtN (s54T nds) s i)
    (hn : s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n) (hn64 : n < 2 ^ 64)
    (hh : s.getMem (BitVec.ofNat 64 (Tab.sa i + 24)) = BitVec.ofNat 64 hd) (hd64 : hd < 2 ^ 64) :
    ∃ t k, k ≤ 11 ∧ SafeSteps s54KgImage s k k t ∧
      t.pc = ad MB (if (s54T nds).cap i ≤ n then 131 else if hd = 0 then 107 else 127) ∧ SEnv nds t ∧
      AtS (s54T nds) t i n ∧ RegsPreserved [.x1, .x5, .x7, .x24, .x25] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have e5 : s.getReg .x22 + s.getReg .x8 <<< ((5#64 : Word).toNat % 64) = BitVec.ofNat 64 (Tab.sa i) := by
    rw [hE.s6, hA.1]
    change _ + BitVec.ofNat 64 i <<< (5 : Nat) = _
    rw [bv_shl_ofNat_eq i 5 (by decide) (by omega), show (0x110000#64 : Word) = BitVec.ofNat 64 0x110000 from rfl,
      bv_ofNat_add]; unfold Tab.sa; congr 1; omega
  obtain ⟨s1, ⟨run1, pc1, rg1, m1⟩, x24, x25⟩ := jm_b0 s hpc e5 (ok_lo (by unfold Tab.sa; omega) (by unfold Tab.sa VM_LO; omega))
  rw [hn] at x25
  have E1 := hE.keepC rg1 (by decide) m1
  have A1 : AtS (s54T nds) s1 i n := ⟨⟨(rg1 _ (by decide)).trans hA.1, (rg1 _ (by decide)).trans hA.2⟩, x24, x25⟩
  obtain ⟨s2, k2, hk2, run2, pc2, E2, A2, rg2, m2⟩ := jm_capB pc1 E1 h1 hi A1 hn64
  have rg12 : RegsPreserved [.x1, .x5, .x24, .x25] s s2 := rg1.trans rg2 (by decide) (by decide)
  have m12 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  by_cases hc : (s54T nds).cap i ≤ n
  · rw [if_pos hc] at pc2
    exact ⟨s2, 3 + k2, by omega, run1.trans run2, by rw [if_pos hc]; exact pc2, E2, A2,
      rg12.mono (by decide), m12⟩
  · rw [if_neg hc] at pc2
    have v : safeAccessValid (s2.getReg .x24 + 24#64) 8 = true := by
      rw [A2.2.1, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, bv_ofNat_add]
      exact ok_lo (by unfold Tab.sa; omega) (by unfold Tab.sa VM_LO; omega)
    obtain ⟨s3, ⟨run3, pc3, rg3, m3⟩⟩ := jm_b5 s2 pc2 v
    have w : s2.getMem (s2.getReg .x24 + 24#64) = BitVec.ofNat 64 hd := by
      rw [A2.2.1, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, bv_ofNat_add, m12, hh]
    have e : (if s2.getMem (s2.getReg .x24 + 24#64) = 0#64 then 107 else 127) = (if hd = 0 then 107 else 127) := by
      rw [w]
      by_cases h0 : hd = 0
      · rw [if_pos (by rw [h0]), if_pos h0]
      · rw [if_neg (fun h => h0 (by have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64] at this; simpa using this)), if_neg h0]
    rw [e] at pc3
    have rg : RegsPreserved [.x1, .x5, .x7, .x24, .x25] s s3 := rg12.trans rg3 (by decide) (by decide)
    have mm : ∀ a, s3.getMem a = s.getMem a := fun a => (m3 a).trans (m12 a)
    exact ⟨s3, 3 + k2 + 2, by omega, (run1.trans run2).trans run3, by rw [if_neg hc]; exact pc3,
      E2.keepC rg3 (by decide) m3,
      ⟨⟨(rg3 _ (by decide)).trans A2.1.1, (rg3 _ (by decide)).trans A2.1.2⟩, (rg3 _ (by decide)).trans A2.2.1, (rg3 _ (by decide)).trans A2.2.2⟩,
      rg, mm⟩

-- (JM3)

/-! # Join, more loop: the half-step test (ms 107–118), skip (119–121), down (122–124) -/

theorem jm_shr1 (st : Nat) (h : st < 2 ^ 64) : BitVec.ofNat 64 st >>> ((1#64 : Word).toNat % 64) = BitVec.ofNat 64 (st / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt h, show (1#64 : Word).toNat % 64 = 1 from rfl, Nat.shiftRight_eq_div_pow,
    bv_ofNat_toNat_of_lt (by omega)]

theorem jm_mid {nds : List (List Node)} {s : MachineState} (hpc : s.pc = ad MB 107) (hE : SEnv nds s) {i st nl nr : Nat}
    (h1 : 1 ≤ i) (hi : i < 412) (hA : AtN (s54T nds) s i) (r24 : s.getReg .x24 = BitVec.ofNat 64 (Tab.sa i))
    (hst : s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st) (h64 : st < 2 ^ 64)
    (hl : s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i) + 8)) = BitVec.ofNat 64 nl)
    (hr : s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i + 1) + 8)) = BitVec.ofNat 64 nr) (hlr : nl + nr < 2 ^ 64) :
    ∃ t k, k ≤ 12 ∧ SafeSteps s54KgImage s k k t ∧
      t.pc = ad MB (if nl + nr ≤ st then 131 else if st / 2 < (if st % 2 = 0 then nl else nr) then 122 else 119) ∧
      t.getReg .x5 = BitVec.ofNat 64 st ∧ (st < nl + nr → t.getReg .x10 = BitVec.ofNat 64 (st / 2) ∧ t.getReg .x6 = BitVec.ofNat 64 (st % 2)) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hs : ∀ j, Tab.sa j = 0x110000 + 32 * j := fun _ => rfl
  have hV : VM_LO = 0xf80000 := rfl
  have e6 : s.getReg .x22 + s.getReg .x8 <<< ((6#64 : Word).toNat % 64) = BitVec.ofNat 64 (Tab.sa (2 * i)) := by
    rw [hE.s6, hA.1]
    change _ + BitVec.ofNat 64 i <<< (6 : Nat) = _
    rw [bv_shl_ofNat_eq i 6 (by decide) (by omega), show (0x110000#64 : Word) = BitVec.ofNat 64 0x110000 from rfl,
      bv_ofNat_add]; rw [hs]; congr 1; omega
  have v8 : safeAccessValid (s.getReg .x24 + 8#64) 8 = true := by
    rw [r24, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ad8]; exact ok_lo (by rw [hs]; omega) (by rw [hs]; omega)
  have vB8 : safeAccessValid (BitVec.ofNat 64 (Tab.sa (2 * i)) + 8#64) 8 = true := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ad8]; exact ok_lo (by rw [hs]; omega) (by rw [hs]; omega)
  have vB40 : safeAccessValid (BitVec.ofNat 64 (Tab.sa (2 * i)) + 40#64) 8 = true := by
    rw [show (40#64 : Word) = BitVec.ofNat 64 40 from rfl, ad8]; exact ok_lo (by rw [hs]; omega) (by rw [hs]; omega)
  obtain ⟨s1, ⟨run1, pc1, rg1, m1⟩, x5, x7, x28⟩ := jm_b7 s hpc e6 v8 vB8 vB40
  have g8 : s.getMem (s.getReg .x24 + 8#64) = BitVec.ofNat 64 st := by
    rw [r24, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ad8, hst]
  have gl : s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i)) + 8#64) = BitVec.ofNat 64 nl := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ad8, hl]
  have gr : s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i)) + 40#64) = BitVec.ofNat 64 nr := by
    rw [show (40#64 : Word) = BitVec.ofNat 64 40 from rfl, ad8, ← hr, hs, hs]; congr 2
  rw [g8] at x5
  rw [gl] at x7
  rw [gr] at x28
  rw [g8, gl, gr, ad8, bv_ofNat_toNat_of_lt h64, bv_ofNat_toNat_of_lt hlr] at pc1
  by_cases c1 : nl + nr ≤ st
  · rw [if_pos (by omega)] at pc1
    exact ⟨s1, 7, le_refl _ |>.trans (by omega), run1, by rw [if_pos c1]; exact pc1, x5, fun h => absurd h (by omega),
      rg1.mono (by decide), m1⟩
  · rw [if_neg (by omega)] at pc1
    obtain ⟨s2, ⟨run2, pc2, rg2, m2⟩, x10, x6⟩ := jm_b14 s1 pc1
    rw [x5, jm_shr1 st h64] at x10
    rw [x5, lz_and1 st h64] at x6
    have e2 : (if BitVec.ofNat 64 (st % 2) = 0#64 then 118 else 117) = (if st % 2 = 0 then 118 else 117) := by
      rcases Nat.mod_two_eq_zero_or_one st with h | h
      · rw [h, if_pos rfl, if_pos rfl]
      · rw [h, if_neg (by decide), if_neg (by decide)]
    rw [x5, lz_and1 st h64, e2] at pc2
    have q10 : (BitVec.ofNat 64 (st / 2)).toNat = st / 2 := bv_ofNat_toNat_of_lt (by omega)
    by_cases c2 : st % 2 = 0
    · rw [if_pos c2] at pc2
      obtain ⟨s3, ⟨run3, pc3, rg3, m3⟩⟩ := jm_b18 s2 pc2
      have y10 : s2.getReg .x10 = BitVec.ofNat 64 (st / 2) := x10
      have y7 : s2.getReg .x7 = BitVec.ofNat 64 nl := (rg2 _ (by decide)).trans x7
      rw [y10, y7, q10, bv_ofNat_toNat_of_lt (by omega)] at pc3
      refine ⟨s3, 7 + 3 + 1, by omega, (run1.trans run2).trans run3, ?_, (rg3 _ (by decide)).trans ((rg2 _ (by decide)).trans x5),
        fun _ => ⟨(rg3 _ (by decide)).trans x10, (rg3 _ (by decide)).trans x6⟩,
        (rg1.trans rg2 (by decide) (by decide)).trans rg3 (fun _ h => h) (by decide), fun a => (m3 a).trans ((m2 a).trans (m1 a))⟩
      rw [if_neg c1, if_pos c2]; exact pc3
    · rw [if_neg c2] at pc2
      obtain ⟨s3, ⟨run3, pc3, rg3, m3⟩, y7⟩ := jm_b17 s2 pc2
      obtain ⟨s4, ⟨run4, pc4, rg4, m4⟩⟩ := jm_b18 s3 pc3
      have y10 : s3.getReg .x10 = BitVec.ofNat 64 (st / 2) := (rg3 _ (by decide)).trans x10
      have y7' : s3.getReg .x7 = BitVec.ofNat 64 nr := y7.trans ((rg2 _ (by decide)).trans x28)
      rw [y10, y7', q10, bv_ofNat_toNat_of_lt (by omega)] at pc4
      refine ⟨s4, 7 + 3 + 1 + 1, by omega, ((run1.trans run2).trans run3).trans run4, ?_,
        (rg4 _ (by decide)).trans ((rg3 _ (by decide)).trans ((rg2 _ (by decide)).trans x5)),
        fun _ => ⟨(rg4 _ (by decide)).trans y10, (rg4 _ (by decide)).trans ((rg3 _ (by decide)).trans x6)⟩,
        (((rg1.trans rg2 (by decide) (by decide)).trans rg3 (fun _ h => h) (by decide)).trans rg4 (fun _ h => h) (by decide)),
        fun a => (m4 a).trans ((m3 a).trans ((m2 a).trans (m1 a)))⟩
      rw [if_neg c1, if_neg c2]; exact pc4

-- (JM4)

/-! # Join, more loop: the invariant at ms 100 -/

/-- Addresses that the join at `i` may change (apart from scratch and nonce words). -/
def JA (nds : List (List Node)) (i a : Nat) : Prop :=
  S54Own (s54T nds) i a ∨ S54Own (s54T nds) (2 * i) a ∨ S54Own (s54T nds) (2 * i + 1) a

/-- Both children during the more loop. `s0`: the state at ms 100. -/
structure JK (nds : List (List Node)) (i nl nr : Nat) (X Y : List PEnt) (s0 s : MachineState) (st : Nat) : Prop where
  sw : ∀ a, Tab.sa (2 * i) ≤ a → a < Tab.sa (2 * i) + 64 → s.getMem (BitVec.ofNat 64 a) = s0.getMem (BitVec.ofNat 64 a)
  el : EntsAt s ((s54T nds).eb (2 * i)) X
  er : EntsAt s ((s54T nds).eb (2 * i + 1)) Y
  kl : 2 ≤ i → S54NodeK (s54T nds) s (2 * i) (min ((st + 1) / 2) nl) X
  kr : 2 ≤ i → S54NodeK (s54T nds) s (2 * i + 1) (min (st / 2) nr) Y
  ul : SameF 48 s0 s ((s54T nds).eb (2 * i)) X.length
  ur : SameF 48 s0 s ((s54T nds).eb (2 * i + 1)) Y.length
  bl : ∀ a, (s54T nds).ub (2 * i) ≤ a → a < (s54T nds).ub (2 * i) + 8 * s54Alloc (2 * i) →
    s.getMem (BitVec.ofNat 64 a) = s0.getMem (BitVec.ofNat 64 a)
  br : ∀ a, (s54T nds).ub (2 * i + 1) ≤ a → a < (s54T nds).ub (2 * i + 1) + 8 * s54Alloc (2 * i + 1) →
    s.getMem (BitVec.ofNat 64 a) = s0.getMem (BitVec.ofNat 64 a)
  rl : X.length ≤ (s54T nds).room (2 * i)
  rr : Y.length ≤ (s54T nds).room (2 * i + 1)
  c0l : s0.getMem (BitVec.ofNat 64 (Tab.sa (2 * i) + 8)) = BitVec.ofNat 64 nl
  c0r : s0.getMem (BitVec.ofNat 64 (Tab.sa (2 * i + 1) + 8)) = BitVec.ofNat 64 nr

structure JM (nds : List (List Node)) (i rd nl nr : Nat) (X Y : List PEnt) (s0 s : MachineState) (es : List PEnt) (st : Nat)
    (q : List (Nat × Nat)) : Prop where
  env : SEnv nds s
  at_ : AtN (s54T nds) s i
  regs : RegsPreserved allClob s0 s
  mem : MemEqOutside (S54Wr (s54T nds)) s0 s
  same : LzSame nds (JA nds i) s0 s
  mark : MarkZ s
  node : S54NodeL (s54T nds) s i rd es
  wst : s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st
  wait : WaitAt (s54T nds) s i st q
  mi : MoreI ((s54T nds).cap i) nl nr es st q
  kv : JK nds i nl nr X Y s0 s st
  nlX : nl ≤ X.length
  nrY : nr ≤ Y.length
  st64 : st < 2 ^ 64

theorem JK.fr {nds : List (List Node)} {i nl nr st : Nat} {X Y : List PEnt} {s0 s t : MachineState} (h1 : 1 ≤ i) (hi : i < 412)
    (h : JK nds i nl nr X Y s0 s st)
    (hm : ∀ j, j = 2 * i ∨ j = 2 * i + 1 → ∀ a, S54Own (s54T nds) j a → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) :
    JK nds i nl nr X Y s0 t st := by
  have n1 : (s54T nds).Nd (2 * i) := ⟨by omega, by change _ < 2 * 412; omega⟩
  have n2 : (s54T nds).Nd (2 * i + 1) := ⟨by omega, by change _ < 2 * 412; omega⟩
  have g1 := hm _ (Or.inl rfl)
  have g2 := hm _ (Or.inr rfl)
  have hl := h.rl
  have hr := h.rr
  refine ⟨fun a a1 a2 => ?_, ents_own54 n1 h.rl g1 h.el, ents_own54 n2 h.rr g2 h.er,
    fun h2 => (h.kl h2).frameW n1 fun a ha _ => g1 a ha, fun h2 => (h.kr h2).frameW n2 fun a ha _ => g2 a ha,
    fun k hk => (fld_congr (fun a b1 b2 => g1 a (Or.inr ⟨n1, Or.inl ⟨b1, by omega⟩⟩)) hk).trans (h.ul k hk),
    fun k hk => (fld_congr (fun a b1 b2 => g2 a (Or.inr ⟨n2, Or.inl ⟨b1, by omega⟩⟩)) hk).trans (h.ur k hk),
    fun a a1 a2 => (g1 a (Or.inr ⟨n1, Or.inr (Or.inr ⟨a1, a2⟩)⟩)).trans (h.bl a a1 a2),
    fun a a1 a2 => (g2 a (Or.inr ⟨n2, Or.inr (Or.inr ⟨a1, a2⟩)⟩)).trans (h.br a a1 a2), h.rl, h.rr, h.c0l, h.c0r⟩
  by_cases c : a < Tab.sa (2 * i) + 32
  · exact (g1 a (Or.inl ⟨a1, c⟩)).trans (h.sw a a1 a2)
  · exact (g2 a (Or.inl ⟨by unfold Tab.sa at *; omega, by unfold Tab.sa at *; omega⟩)).trans (h.sw a a1 a2)

/-- Changes only at node `i` (and scratch, nonce words) keep the children. -/
theorem jm_kids_of_same {nds : List (List Node)} {i : Nat} {A : Nat → Prop} {s t : MachineState} (h1 : 1 ≤ i) (hi : i < 412)
    (h : LzSame nds A s t) (hA : ∀ a, A a → S54Own (s54T nds) i a) :
    ∀ j, j = 2 * i ∨ j = 2 * i + 1 → ∀ a, S54Own (s54T nds) j a → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) :=
  fun j hj a ho => h.own (j := j) (by omega) ho fun ha =>
    absurd (s54T_sep nds j i a (by omega) (by omega) (by omega) (by omega) ho (hA a ha)) (by omega)

theorem jm_markZ {nds : List (List Node)} {A : Nat → Prop} {s t : MachineState} (h : MarkZ s) (hs : LzSame nds A s t)
    (hA : ∀ a, A a → ∃ j, 1 ≤ j ∧ j < 824 ∧ S54Own (s54T nds) j a) : MarkZ t := fun k hk => by
  refine (hs _ (by unfold aMK MEMORY_BYTES; omega) (by unfold Scr aMK; simp only [s54T, S54_SP_F, KG_SP69]; omega)
    (by unfold LzNz aMK; omega) fun ha => ?_).trans (h k hk)
  obtain ⟨j, j1, j2, ho⟩ := hA _ ha
  have := (s54_own_wrk nds j2 ho).1
  unfold aMK at this; omega

theorem jm_JA {nds : List (List Node)} {i a : Nat} (h1 : 1 ≤ i) (hi : i < 412) (h : JA nds i a) :
    ∃ j, 1 ≤ j ∧ j < 824 ∧ S54Own (s54T nds) j a := by
  rcases h with h | h | h
  · exact ⟨i, h1, by omega, h⟩
  · exact ⟨2 * i, by omega, by omega, h⟩
  · exact ⟨2 * i + 1, by omega, by omega, h⟩

theorem jm_memW {nds : List (List Node)} {s0 s t : MachineState} {rs : List (Nat × Nat)}
    (h : MemEqOutside (S54Wr (s54T nds)) s0 s) (h' : MemEqOutside rs s t)
    (hr : ∀ r ∈ rs, 0x110000 ≤ r.1 ∧ r.2 ≤ S54_TAB_HI) : MemEqOutside (S54Wr (s54T nds)) s0 t := fun a ha =>
  (h' a fun r hm => by
    have := hr r hm
    have := ha (0x110000, S54_TAB_HI) (by simp [S54Wr])
    omega).trans (h a ha)

theorem JK.cl {nds : List (List Node)} {i nl nr st : Nat} {X Y : List PEnt} {s0 s : MachineState} (h : JK nds i nl nr X Y s0 s st) :
    s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i) + 8)) = BitVec.ofNat 64 nl := (h.sw _ (by omega) (by omega)).trans h.c0l
theorem JK.cr {nds : List (List Node)} {i nl nr st : Nat} {X Y : List PEnt} {s0 s : MachineState} (h : JK nds i nl nr X Y s0 s st) :
    s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i + 1) + 8)) = BitVec.ofNat 64 nr :=
  (h.sw _ (by unfold Tab.sa; omega) (by unfold Tab.sa; omega)).trans h.c0r

theorem jm_cap1 (nds : List (List Node)) : (s54T nds).cap 1 = 0 := show s54Cap 1 = 0 by decide

-- (JM5)

/-! # Join, more loop: an ask round (ms 100 → 127 → 129 → 100) -/

theorem jm_wait_fr {nds : List (List Node)} {s t : MachineState} {i st : Nat} {q : List (Nat × Nat)} (h1 : 1 ≤ i) (hi : i < 412)
    (h : WaitAt (s54T nds) s i st q) (hq : ∀ p ∈ q, p.1 < (s54T nds).room (2 * i) ∧ p.2 < (s54T nds).room (2 * i + 1))
    (hm : ∀ a, (Tab.sa i + 16 ≤ a ∧ a < Tab.sa i + 32) ∨ S54Own (s54T nds) (2 * i + st % 2) a →
      t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) : WaitAt (s54T nds) t i st q := by
  obtain ⟨e, ps, rfl, w2, w3, w4⟩ := h
  have hc : (s54T nds).Nd (2 * i + st % 2) := ⟨by omega, by have := Nat.mod_lt st (show 2 > 0 by omega); change _ < 2 * 412; omega⟩
  have hps : ∀ j ∈ ps, j < (s54T nds).room (2 * i + st % 2) := fun j hj => by
    have := hq _ (List.mem_map.mpr ⟨j, hj, rfl⟩)
    rcases Nat.mod_two_eq_zero_or_one st with h0 | h0
    · simp only [h0, if_neg (show ¬ (0 = 1) by omega)] at this ⊢; simpa using this.1
    · simp only [h0, if_pos rfl] at this ⊢; simpa using this.2
  refine ⟨e, ps, rfl, (hm _ (Or.inl ⟨by omega, by omega⟩)).trans w2, (hm _ (Or.inl ⟨by omega, by omega⟩)).trans w3, ?_⟩
  exact Chain.frameZ (n := (s54T nds).room (2 * i + st % 2))
    (fun j hj => hm _ (Or.inr (Or.inr ⟨hc, Or.inl ⟨by omega, by omega⟩⟩))) ps hps w4

theorem jm_memEq {rs : List (Nat × Nat)} {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) : MemEqOutside rs s t :=
  fun a _ => h a

set_option maxHeartbeats 8000000 in
theorem jm_ask {nds : List (List Node)} {c : Ctx} (plain : Signer.Plain c) {i rd nl nr k x st : Nat} {l r : PSt}
    {es : List PEnt} {p : Nat × Nat} {q : List (Nat × Nat)} {s0 s : MachineState} (h1 : 1 ≤ i) (hi : i < 412)
    (hq : IsAsk (c.ask k x 0) ((s54T nds).hdJ i) (s54T nds).x2)
    (h : JM nds i rd nl nr l.es r.es s0 s es st (p :: q)) (hpc : s.pc = ad MB 100) (hn : es.length < (s54T nds).cap i) :
    AmtS s (askP c k x l r p) 110 fun t e _ m => m = 1 ∧ t.pc = ad MB 100 ∧ JM nds i rd nl nr l.es r.es s0 t (es ++ [e]) st q := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hs : ∀ j, Tab.sa j = 0x110000 + 32 * j := fun _ => rfl
  have hEH : S54_ENT_HI = 0x58c000 := rfl
  have hTH : S54_TAB_HI = 0xddf000 := rfl
  have i2 : 2 ≤ i := by
    by_contra hc
    obtain rfl : i = 1 := by omega
    rw [jm_cap1] at hn; omega
  have hNd : (s54T nds).Nd i := ⟨by omega, by change i < 2 * 412; omega⟩
  have n1 : (s54T nds).Nd (2 * i) := ⟨by omega, by change _ < 2 * 412; omega⟩
  have n2 : (s54T nds).Nd (2 * i + 1) := ⟨by omega, by change _ < 2 * 412; omega⟩
  have rmi : (s54T nds).room i = 2 * (s54T nds).cap i := if_pos (show i < 412 by omega)
  have cpi := (s54_room_le nds hNd).1
  have rl := h.kv.rl
  have rr := h.kv.rr
  have rcl := (s54_room_le nds n1).1
  have rcr := (s54_room_le nds n2).1
  have nlX := h.nlX
  have nrY := h.nrY
  have hpr := h.mi.rng p (List.mem_append_right _ List.mem_cons_self)
  have hqr : ∀ y ∈ q, y.1 < (s54T nds).room (2 * i) ∧ y.2 < (s54T nds).room (2 * i + 1) := fun y hy => by
    have := h.mi.rng y (List.mem_append_right _ (List.mem_cons_of_mem _ hy)); omega
  obtain ⟨e0, ps, hqps, w16, w24, wch⟩ := h.wait
  obtain ⟨j0, ps', rfl⟩ : ∃ j0 ps', ps = j0 :: ps' := by
    cases ps with
    | nil => simp at hqps
    | cons j0 ps' => exact ⟨j0, ps', rfl⟩
  have hj0 : j0 < 2 ^ 16 := by
    simp only [List.map_cons, List.cons.injEq] at hqps
    obtain ⟨hp, -⟩ := hqps
    split_ifs at hp <;> (rw [hp] at hpr; dsimp only at hpr; omega)
  have st64 : st < 2 ^ 64 := by have := h.st64; omega
  have hlen := h.node.room
  -- head
  obtain ⟨s1, k1, hk1, run1, pc1, E1, A1, rg1, m1⟩ := jm_head hpc h.env h1 hi h.at_ h.node.cnt (by omega) w24 (by simp only [hd1]; omega)
  rw [if_neg (by omega), if_neg (by simp [hd1])] at pc1
  have P := jm_pairH plain pc1 E1 i2 hi A1 hq ((m1 _).trans h.wst) st64 (lz_wait_same m1 h.wait)
    (ents_own54 n1 rl (fun a _ => m1 _) h.kv.el) (ents_own54 n2 rr (fun a _ => m1 _) h.kv.er) rl rr (by omega) (by omega)
  rw [← bind_pure (askP c k x l r p)]
  refine AmtS.steps (k1 := 11) (K := 99) run1 hk1 (AmtS.bind P (by omega) ?_)
  rintro t e κ m hκ ⟨rfl, pct, Et, At, Rt, eli, eri, Wt, St, Kt⟩
  -- `jal ms_append`
  obtain ⟨s2, run2, pc2, ra2, rg2, m2⟩ := bcall (k := 129) (w := 0x4f0000ef#32) (off := 1264#21) (tgt := S54_PC_ms_append)
    (by decide) (by decide) rfl (by decide) t pct
  have E2 := Et.keepC rg2 (by decide) m2
  have A2 : AtS (s54T nds) s2 i es.length :=
    ⟨⟨(rg2 _ (by decide)).trans At.1.1, (rg2 _ (by decide)).trans At.1.2⟩, (rg2 _ (by decide)).trans At.2.1, (rg2 _ (by decide)).trans At.2.2⟩
  have Nt : S54NodeL (s54T nds) t i rd es := h.node.frameW hNd fun a ho h' =>
    (St.own (j := i) (by omega) ho fun h3 => h' ⟨by omega, h3.2⟩).trans (m1 _)
  have N2 := Nt.frameZ hNd fun a _ => m2 _
  obtain ⟨r10, r11, hv, r12, l0, l1⟩ := Rt
  obtain ⟨s3, run3, pc3, A3, N3, rg3, mo3⟩ := lz_app pc2 E2 hNd A2 N2 (by omega) ((rg2 _ (by decide)).trans r10)
    ((rg2 _ (by decide)).trans r11) hv ((rg2 _ (by decide)).trans r12) l0 l1
  rw [ra2] at pc3
  obtain ⟨s4, ⟨run4, pc4, rg4, m4⟩⟩ := jm_b30 s3 pc3
  obtain ⟨eb1, e8, e0', eB⟩ := s54_eb_ok nds hNd
  have E3 := E2.frameT (fun r hr => rg3 r (by revert hr r; decide)) fun a ha h h' =>
    bOut mo3 ha fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · dsimp only; omega
      · dsimp only; rw [hs]; omega
  have E4 := E3.keepC rg4 (by decide) m4
  -- what changed from `s` to `s4`: node `i` only
  have S : LzSame nds (S54Own (s54T nds) i) s s4 := fun a ha h3 h4 h5 => by
    refine (m4 _).trans ((bOut mo3 ha fun r hr => ?_).trans ((m2 _).trans ((St a ha h3 h4 fun h6 => h5 ?_).trans (m1 _))))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · dsimp only
        by_contra h7
        exact h5 (Or.inr ⟨hNd, Or.inl ⟨by omega, by omega⟩⟩)
      · dsimp only
        by_contra h7
        exact h5 (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inl ⟨by omega, by omega⟩
  have SJ : LzSame nds (JA nds i) s s4 := S.mono fun a h => Or.inl h
  have kid := jm_kids_of_same h1 hi S (fun a h => h)
  refine (AmtS.steps (k1 := 14) (K := 0) (run2.trans (run3.trans run4)) (by omega) (AmtS.pure ?_)).mono (by omega)
    (fun _ _ _ _ _ h => h)
  refine ⟨rfl, pc4, ?_⟩
  refine ⟨E4, ⟨(rg4 _ (by decide)).trans A3.1.1, (rg4 _ (by decide)).trans A3.1.2⟩, ?_, ?_, h.same.trans SJ,
    jm_markZ h.mark SJ (fun a ha => jm_JA h1 hi ha), N3.frameZ hNd (fun a _ => m4 _), ?_, ?_,
    h.mi.ask hn (by simp only [ixs, eli, eri]), h.kv.fr h1 hi kid, h.nlX, h.nrY, h.st64⟩
  · exact (((h.regs.trans (rpA rg1) (fun _ h => h) (fun _ h => h)).trans Kt.1 (fun _ h => h) (fun _ h => h)).trans
      (rpA (rg2.trans rg3 (c := [.x1, .x5, .x6, .x13, .x25]) (by decide) (by decide))) (fun _ h => h) (fun _ h => h)).trans (rpA rg4) (fun _ h => h) (fun _ h => h)
  · have a2 : MemEqOutside (S54Wr (s54T nds)) s0 s2 := fun a ha => (m2 a).trans ((Kt.2 a ha).trans ((m1 a).trans (h.mem a ha)))
    have a3 := jm_memW a2 mo3 (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · dsimp only; omega
      · dsimp only; rw [hs]; omega)
    exact fun a ha => (m4 a).trans (a3 a ha)
  · refine (m4 _).trans ((bOut mo3 (by rw [hs]; omega) fun r hr => ?_).trans ((m2 _).trans ((St _ (by rw [hs]; omega)
      (by unfold Scr; simp only [s54T, S54_SP_F, KG_SP69]; rw [hs]; omega) (by unfold LzNz; rw [hs]; omega) (by omega)).trans
      ((m1 _).trans h.wst))))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · dsimp only; rw [hs]; omega
    · dsimp only; omega
  · refine jm_wait_fr h1 hi Wt hqr fun a ha => ?_
    have haM : a < MEMORY_BYTES := by
      rcases ha with ha | ha
      · rw [hs] at ha; omega
      · exact (s54Own_scr nds (by have := Nat.mod_lt st (show 2 > 0 by omega); omega) ha).2
    refine (m4 _).trans ((bOut mo3 haM fun r hr => ?_).trans (m2 _))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases ha with ha | ha
    · rcases hr with rfl | rfl
      · dsimp only; rw [hs] at ha; have := s54_eb_ok nds hNd; omega
      · dsimp only; omega
    · have hc : 2 * i + st % 2 < 824 := by have := Nat.mod_lt st (show 2 > 0 by omega); omega
      by_contra hc'
      have hO : S54Own (s54T nds) i a := by
        rcases hr with rfl | rfl
        · exact Or.inr ⟨hNd, Or.inl ⟨by dsimp only at hc'; omega, by dsimp only at hc'; omega⟩⟩
        · exact Or.inl ⟨by dsimp only at hc'; omega, by dsimp only at hc'; omega⟩
      have := s54T_sep nds _ _ a (by omega) hc (by omega) (by omega) ha hO
      omega

-- (JM6)

/-! # Join, more loop: a skipped half-step (ms 100 → 107 → 119 → 100) -/

set_option maxHeartbeats 8000000 in
theorem jm_skip {nds : List (List Node)} {i rd nl nr st : Nat} {l r : PSt}
    {es : List PEnt} {s0 s : MachineState} (h1 : 2 ≤ i) (hi : i < 412)
    (h : JM nds i rd nl nr l.es r.es s0 s es st []) (hpc : s.pc = ad MB 100) (hn : es.length < (s54T nds).cap i)
    (hlt : st < nl + nr) (hsk : ¬ st / 2 < if st % 2 = 0 then nl else nr) :
    ∃ t k, k ≤ 30 ∧ SafeSteps s54KgImage s k k t ∧ t.pc = ad MB 100 ∧
      JM nds i rd nl nr l.es r.es s0 t es (st + 1) (newP ((s54T nds).bt (2 * i)) (l.es.take nl) (r.es.take nr) st) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hs : ∀ j, Tab.sa j = 0x110000 + 32 * j := fun _ => rfl
  have hNd : (s54T nds).Nd i := ⟨h1, by change i < 2 * 412; omega⟩
  rw [jm_newP_skip (β := (s54T nds).bt (2 * i)) (X := l.es) (Y := r.es) hsk]
  have rl := h.kv.rl
  have rr := h.kv.rr
  have rcl := (s54_room_le nds (i := 2 * i) ⟨by omega, by change _ < 2 * 412; omega⟩).1
  have rcr := (s54_room_le nds (i := 2 * i + 1) ⟨by omega, by change _ < 2 * 412; omega⟩).1
  have nlX := h.nlX
  have nrY := h.nrY
  have hlen := h.node.room
  have cpi := (s54_room_le nds hNd).1
  obtain ⟨e0, ps, hqps, w16, w24, wch⟩ := h.wait
  obtain rfl : ps = [] := by cases ps with | nil => rfl | cons _ _ => simp at hqps
  have st64 : st + 1 < 2 ^ 64 := by omega
  obtain ⟨s1, k1, hk1, run1, pc1, E1, A1, rg1, m1⟩ := jm_head hpc h.env (by omega) hi h.at_ h.node.cnt (by omega) w24 (by simp [hd1])
  rw [if_neg (by omega), if_pos (by simp [hd1])] at pc1
  obtain ⟨s2, k2, hk2, run2, pc2, x5, -, rg2, m2⟩ := jm_mid pc1 E1 (by omega) hi A1.1 A1.2.1 ((m1 _).trans h.wst) (by omega)
    ((m1 _).trans h.kv.cl) ((m1 _).trans h.kv.cr) (by omega)
  rw [if_neg (by omega), if_neg hsk] at pc2
  have x24 : s2.getReg .x24 = BitVec.ofNat 64 (Tab.sa i) := (rg2 _ (by decide)).trans A1.2.1
  obtain ⟨s3, run3, pc3, rg3, m3⟩ := jm_b19 s2 pc2 (by
    rw [x24, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ad8]; exact ok_lo (by rw [hs]; omega) (by rw [hs]; have : VM_LO = 0xf80000 := rfl; omega))
  have m12 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have m3' : ∀ a, a < MEMORY_BYTES → a ≠ Tab.sa i + 8 → s3.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha hne => by
    rw [m3, x24, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ad8, if_neg (ne' ha.le (by rw [hs]; omega) hne), m12]
  have w8 : s3.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 (st + 1) := by
    rw [m3, x24, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ad8, if_pos rfl, x5, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, ad8]
  have m3w : ∀ a : Word, a.toNat ≠ Tab.sa i + 8 → s3.getMem a = s.getMem a := fun a ha => by
    rw [m3, x24, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ad8, if_neg (fun he => ha (by rw [he, tn (by rw [hs]; omega)])), m12]
  have S : LzSame nds (S54Own (s54T nds) i) s s3 := fun a ha _ _ h5 =>
    m3' a ha fun he => h5 (Or.inl ⟨by omega, by omega⟩)
  have SJ : LzSame nds (JA nds i) s s3 := S.mono fun a h => Or.inl h
  have K := h.kv.fr (by omega) hi (jm_kids_of_same (by omega) hi S (fun a h => h))
  have rgS : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x24, .x25, .x28, .x29] s s3 :=
    (rg1.trans rg2 (c := [.x1, .x5, .x6, .x7, .x10, .x24, .x25, .x28, .x29]) (by decide) (by decide)).trans rg3 (by decide) (by decide)
  have rg : RegsPreserved allClob s s3 :=
    ((rpA rg1).trans (rpA rg2) (fun _ h => h) (fun _ h => h)).trans (rpA rg3) (fun _ h => h) (fun _ h => h)
  have nmi : MoreI ((s54T nds).cap i) nl nr es (st + 1) [] := by
    have a1 : (l.es.take nl).length = nl := by rw [List.length_take]; omega
    have a2 : (r.es.take nr).length = nr := by rw [List.length_take]; omega
    have := (a1 ▸ a2 ▸ h.mi : MoreI _ (l.es.take nl).length (r.es.take nr).length es st []).read (b := (s54T nds).bt (2 * i))
    rw [jm_newP_skip hsk, a1, a2] at this
    exact this
  refine ⟨s3, k1 + k2 + 3, by omega, (run1.trans run2).trans run3, pc3, ?_⟩
  refine ⟨h.env.frameB (fun r hr => rgS r (by revert hr r; decide)) (fun a ha h' => m3' a ha (by rw [hs]; omega)),
    ⟨(rgS _ (by decide)).trans h.at_.1, (rgS _ (by decide)).trans h.at_.2⟩, h.regs.trans rg (fun _ h => h) (fun _ h => h),
    fun a ha => (m3w a (by have := ha (0x110000, S54_TAB_HI) (by simp [S54Wr]); have : S54_TAB_HI = 0xddf000 := rfl; rw [hs]; omega)).trans (h.mem a ha),
    h.same.trans SJ, jm_markZ h.mark SJ (fun a ha => jm_JA (by omega) hi ha),
    h.node.frameW hNd (fun a ho h' => m3' a (s54Own_scr nds (by omega) ho).2 (fun he => h' ⟨by omega, by omega⟩)),
    w8, ⟨e0, [], rfl, (m3' _ (by rw [hs]; omega) (by omega)).trans w16, (m3' _ (by rw [hs]; omega) (by omega)).trans w24, trivial⟩,
    nmi, ⟨K.sw, K.el, K.er, fun h2 => ?_, fun h2 => ?_, K.ul, K.ur, K.bl, K.br, K.rl, K.rr, K.c0l, K.c0r⟩, h.nlX, h.nrY, by omega⟩
  · rw [show min ((st + 1 + 1) / 2) nl = min ((st + 1) / 2) nl by split_ifs at hsk <;> omega]; exact K.kl h2
  · rw [show min ((st + 1) / 2) nr = min (st / 2) nr by split_ifs at hsk <;> omega]; exact K.kr h2

-- (JM7)

/-! # Join, more loop: a read half-step (ms 100 → 107 → 122 → read → 100) -/

set_option maxHeartbeats 16000000 in
theorem jm_rdr {nds : List (List Node)} {i rd nl nr st : Nat} {l r : PSt}
    {es : List PEnt} {s0 s : MachineState} (h1 : 2 ≤ i) (hi : i < 412)
    (h : JM nds i rd nl nr l.es r.es s0 s es st []) (hpc : s.pc = ad MB 100) (hn : es.length < (s54T nds).cap i)
    (hlt : st < nl + nr) (hrd : st / 2 < if st % 2 = 0 then nl else nr) :
    ∃ t k cyc, k ≤ 110 ∧ SafeSteps s54KgImage s k cyc t ∧ t.pc = ad MB 100 ∧
      JM nds i rd nl nr l.es r.es s0 t es (st + 1) (newP ((s54T nds).bt (2 * i)) (l.es.take nl) (r.es.take nr) st) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hs : ∀ j, Tab.sa j = 0x110000 + 32 * j := fun _ => rfl
  have hTH : S54_TAB_HI = 0xddf000 := rfl
  have hNd : (s54T nds).Nd i := ⟨h1, by change i < 2 * 412; omega⟩
  have n1 : (s54T nds).Nd (2 * i) := ⟨by omega, by change _ < 2 * 412; omega⟩
  have n2 : (s54T nds).Nd (2 * i + 1) := ⟨by omega, by change _ < 2 * 412; omega⟩
  have rl := h.kv.rl
  have rr := h.kv.rr
  have rcl := (s54_room_le nds n1).1
  have rcr := (s54_room_le nds n2).1
  have nlX := h.nlX
  have nrY := h.nrY
  have hlen := h.node.room
  have cpi := (s54_room_le nds hNd).1
  have st2 : st % 2 < 2 := Nat.mod_lt _ (by omega)
  obtain ⟨e0, ps, hqps, w16, w24, wch⟩ := h.wait
  obtain rfl : ps = [] := by cases ps with | nil => rfl | cons _ _ => simp at hqps
  obtain ⟨s1, k1, hk1, run1, pc1, E1, A1, rg1, m1⟩ := jm_head hpc h.env (by omega) hi h.at_ h.node.cnt (by omega) w24 (by simp [hd1])
  rw [if_neg (by omega), if_pos (by simp [hd1])] at pc1
  obtain ⟨s2, k2, hk2, run2, pc2, x5, x106, rg2, m2⟩ := jm_mid pc1 E1 (by omega) hi A1.1 A1.2.1 ((m1 _).trans h.wst) (by omega)
    ((m1 _).trans h.kv.cl) ((m1 _).trans h.kv.cr) (by omega)
  rw [if_neg (by omega), if_pos hrd] at pc2
  obtain ⟨x10, x6⟩ := x106 hlt
  obtain ⟨s3, ⟨run3, pc3, rg3, m3⟩, y8, y9⟩ := jm_b22 s2 pc2
  have z8 : s3.getReg .x8 = BitVec.ofNat 64 (2 * i + st % 2) := by
    rw [y8, x6, (rg2 _ (by decide)).trans A1.1.1, show ((1#64 : Word).toNat % 64) = 1 from rfl, lz_shl1 i (by omega), ad8]
  have z9 : s3.getReg .x9 = BitVec.ofNat 64 ((s54T nds).row (2 * i + st % 2)) := by
    rw [y9, (rg2 _ (by decide)).trans A1.1.2, show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, ad8]
    congr 1
    show 0xfffd30 + 64 * i.log2 + 64 = 0xfffd30 + 64 * (2 * i + st % 2).log2
    rw [log2_kid54 (by omega) st2]; ring
  obtain ⟨s4, run4, pc4, ra4, rg4, m4⟩ := bcall (k := 125) (w := 0x788000ef#32) (off := 1928#21) (tgt := S54_PC_ms_read)
    (by decide) (by decide) rfl (by decide) s3 pc3
  have m14 : ∀ a, s4.getMem a = s.getMem a := fun a => (m4 a).trans ((m3 a).trans ((m2 a).trans (m1 a)))
  have rg14 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x24, .x25, .x28, .x29] s s4 :=
    (((rg1.trans rg2 (c := [.x1, .x5, .x6, .x7, .x10, .x24, .x25, .x28, .x29]) (by decide) (by decide)).trans rg3
      (c := [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x24, .x25, .x28, .x29]) (by decide) (by decide)).trans rg4 (by decide) (by decide))
  have E4 := h.env.keepC rg14 (by decide) m14
  -- the two children
  have hN : S54NodeK (s54T nds) s4 (2 * i + st % 2) (st / 2) (if st % 2 = 0 then l.es else r.es) := by
    rcases Nat.mod_two_eq_zero_or_one st with h0 | h0
    · simp only [h0, if_pos] at hrd ⊢
      have := (h.kv.kl h1).frameW n1 fun a _ _ => m14 _
      rwa [show min ((st + 1) / 2) nl = st / 2 by omega] at this
    · simp only [h0, if_neg (show ¬ (1 = 0) by omega)] at hrd ⊢
      have := (h.kv.kr h1).frameW n2 fun a _ _ => m14 _
      rwa [show min (st / 2) nr = st / 2 by omega] at this
  have hD : S54NodeK (s54T nds) s4 (2 * i + (st + 1) % 2) (if st % 2 = 0 then min (st / 2) nr else min (st / 2 + 1) nl)
      (if st % 2 = 0 then r.es else l.es) := by
    rcases Nat.mod_two_eq_zero_or_one st with h0 | h0
    · simp only [h0, if_pos, show (st + 1) % 2 = 1 by omega]
      exact (h.kv.kr h1).frameW n2 fun a _ _ => m14 _
    · simp only [h0, if_neg (show ¬ (1 = 0) by omega), show (st + 1) % 2 = 0 by omega, Nat.add_zero]
      have := (h.kv.kl h1).frameW n1 fun a _ _ => m14 _
      rwa [show min ((st + 1) / 2) nl = min (st / 2 + 1) nl by omega] at this
  have hj : st / 2 < (if st % 2 = 0 then l.es else r.es).length := by split_ifs at hrd ⊢ <;> omega
  obtain ⟨s5, k5, c5, hk5, run5, pc5, A5, N5, D5, st5, W5, rg5, fr5, mo5, ub5, sf5⟩ :=
    jm_read pc4 E4 (p := i) (c := 2 * i + st % 2) (d := 2 * i + (st + 1) % 2) (j := st / 2) (n := es.length) (st := st)
      (by omega) hi rfl rfl ⟨(rg4 _ (by decide)).trans z8, (rg4 _ (by decide)).trans z9⟩ ((rg4 _ (by decide)).trans ((rg3 _ (by decide)).trans x10))
      ((m14 _).trans h.node.cnt) ((m14 _).trans h.wst) (by omega) h1 hN hj hD
  rw [ra4] at pc5
  obtain ⟨s6, ⟨run6, pc6, rg6, m6⟩⟩ := jm_b26 s5 pc5
  have hcN : (s54T nds).Nd (2 * i + st % 2) := ⟨by omega, by change _ < 2 * 412; omega⟩
  have hF : (s54T nds).F = 0xfffca0 := rfl
  have hdN : (s54T nds).Nd (2 * i + (st + 1) % 2) := ⟨by omega, by have := Nat.mod_lt (st + 1) (show 2 > 0 by omega); change _ < 2 * 412; omega⟩
  -- memory: what changed from `s` to `s6`
  have F : ∀ a, a < MEMORY_BYTES → ¬ (0xfffca0 + 112 ≤ a ∧ a < 0xfffca0 + 144) →
      ¬ (S54Own (s54T nds) (2 * i + st % 2) a ∧ ¬ (Tab.sa (2 * i + st % 2) ≤ a ∧ a < Tab.sa (2 * i + st % 2) + 32)) →
      ¬ (Tab.sa i + 8 ≤ a ∧ a < Tab.sa i + 32) → s6.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) :=
    fun a ha h2 h3 h4 => (m6 _).trans ((fr5 a ha h2 h3 h4).trans (m14 _))
  have SJ : LzSame nds (JA nds i) s s6 := fun a ha hS hZ hA => F a ha
    (fun h' => hS (Or.inr ⟨by rw [hF]; omega, by rw [hF]; omega⟩))
    (fun ⟨h', _⟩ => hA (by rcases Nat.mod_two_eq_zero_or_one st with h0 | h0 <;> rw [h0] at h' <;> simp only [JA] <;> tauto))
    (fun h' => hA (Or.inl (Or.inl ⟨by omega, by omega⟩)))
  -- the other child is untouched
  have FD : ∀ a, S54Own (s54T nds) (2 * i + (st + 1) % 2) a → s6.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
    intro a ho
    obtain ⟨sc, ha⟩ := s54Own_scr nds (by omega) ho
    refine F a ha (fun h' => sc (Or.inr ⟨by rw [hF]; omega, by rw [hF]; omega⟩))
      (fun ⟨h', _⟩ => ?_) (fun h' => ?_)
    · have := s54T_sep nds _ _ a (by omega) (by omega) (by omega) (by omega) h' ho
      omega
    · have := s54T_sep nds _ i a (by omega) (by omega) (by omega) (by omega) ho (Or.inl ⟨by omega, by omega⟩)
      have := Nat.mod_lt (st + 1) (show 2 > 0 by omega)
      omega
  have FI : ∀ a, S54Own (s54T nds) i a → ¬ (Tab.sa i + 8 ≤ a ∧ a < Tab.sa i + 32) →
      s6.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
    intro a ho hx
    obtain ⟨sc, ha⟩ := s54Own_scr nds (by omega) ho
    refine F a ha (fun h' => sc (Or.inr ⟨by rw [hF]; omega, by rw [hF]; omega⟩))
      (fun ⟨h', _⟩ => ?_) hx
    have := s54T_sep nds _ i a (by omega) (by omega) (by omega) (by omega) h' ho
    omega
  have rg : RegsPreserved allClob s s6 :=
    ((rpA rg14).trans (rpA rg5) (fun _ h => h) (fun _ h => h)).trans (rpA rg6) (fun _ h => h) (fun _ h => h)
  have nmi : MoreI ((s54T nds).cap i) nl nr es (st + 1) (newP ((s54T nds).bt (2 * i)) (l.es.take nl) (r.es.take nr) st) := by
    have a1 : (l.es.take nl).length = nl := by rw [List.length_take]; omega
    have a2 : (r.es.take nr).length = nr := by rw [List.length_take]; omega
    have := (a1 ▸ a2 ▸ h.mi : MoreI _ (l.es.take nl).length (r.es.take nr).length es st []).read (b := (s54T nds).bt (2 * i))
    rw [a1, a2] at this
    exact this
  have W6 : WaitAt (s54T nds) s6 i (st + 1) (newP ((s54T nds).bt (2 * i)) (l.es.take nl) (r.es.take nr) st) := by
    have W := lz_wait_same m6 W5
    rw [jm_btc nds (by omega) hi st2] at W
    rw [jm_newP_read nlX nrY hrd]
    rcases Nat.mod_two_eq_zero_or_one st with h0 | h0
    · simp only [h0, if_pos, show (st + 1) % 2 = 1 by omega] at W ⊢
      exact W
    · simp only [h0, if_neg (show ¬ (1 = 0) by omega), show (st + 1) % 2 = 0 by omega, if_neg (show ¬ (0 = 1) by omega)] at W ⊢
      rwa [show min (st / 2 + 1) nl = min (st / 2 + 1) nl from rfl] at W
  have N6 := N5.frameW hcN fun a _ _ => m6 _
  have D6 := D5.frameW hdN fun a _ _ => m6 _
  have sw6 : ∀ a, Tab.sa (2 * i) ≤ a → a < Tab.sa (2 * i) + 64 → s6.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
    intro a a1 a2
    refine F a (by rw [hs] at a2; omega) (by rw [hs] at a2; omega) (fun ⟨ho, hx⟩ => hx ⟨?_, ?_⟩) (by rw [hs, hs] at *; omega)
    · have hO : S54Own (s54T nds) (2 * i + (if a < Tab.sa (2 * i) + 32 then 0 else 1)) a := by
        split_ifs with hh
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inl ⟨by rw [hs, hs] at *; omega, by rw [hs, hs] at *; omega⟩
      have := s54T_sep nds _ _ a (by omega) (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega) ho hO
      split_ifs at this with hh <;> rw [hs, hs] at * <;> omega
    · have hO : S54Own (s54T nds) (2 * i + (if a < Tab.sa (2 * i) + 32 then 0 else 1)) a := by
        split_ifs with hh
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inl ⟨by rw [hs, hs] at *; omega, by rw [hs, hs] at *; omega⟩
      have := s54T_sep nds _ _ a (by omega) (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega) ho hO
      split_ifs at this with hh <;> rw [hs, hs] at * <;> omega
  have sfc : SameF 48 s s6 ((s54T nds).eb (2 * i + st % 2)) (if st % 2 = 0 then l.es else r.es).length := fun k hk => by
    have e1 : fld 48 s6 ((s54T nds).eb (2 * i + st % 2)) k = fld 48 s5 ((s54T nds).eb (2 * i + st % 2)) k := by
      unfold fld Sr.lw; rw [m6]
    have e2 : fld 48 s4 ((s54T nds).eb (2 * i + st % 2)) k = fld 48 s ((s54T nds).eb (2 * i + st % 2)) k := by
      unfold fld Sr.lw; rw [m14]
    rw [e1, sf5 k hk, e2]
  have ubc : ∀ a, (s54T nds).ub (2 * i + st % 2) ≤ a → a < (s54T nds).ub (2 * i + st % 2) + 8 * s54Alloc (2 * i + st % 2) →
      s6.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a a1 a2 => (m6 _).trans ((ub5 a a1 a2).trans (m14 _))
  have sfd : ∀ {Z : List PEnt}, Z.length ≤ (s54T nds).room (2 * i + (st + 1) % 2) →
      SameF 48 s s6 ((s54T nds).eb (2 * i + (st + 1) % 2)) Z.length := fun hZ k hk =>
    fld_congr (fun a b1 b2 => FD a (Or.inr ⟨hdN, Or.inl ⟨b1, by omega⟩⟩)) hk
  have ubd : ∀ a, (s54T nds).ub (2 * i + (st + 1) % 2) ≤ a → a < (s54T nds).ub (2 * i + (st + 1) % 2) + 8 * s54Alloc (2 * i + (st + 1) % 2) →
      s6.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a a1 a2 => FD a (Or.inr ⟨hdN, Or.inr (Or.inr ⟨a1, a2⟩)⟩)
  have K : JK nds i nl nr l.es r.es s0 s6 (st + 1) := by
    have K0 := h.kv
    rcases Nat.mod_two_eq_zero_or_one st with h0 | h0
    · simp only [h0, if_pos, Nat.add_zero, show (st + 1) % 2 = 1 by omega] at N6 D6 sfc ubc sfd ubd hrd hj
      refine ⟨fun a a1 a2 => (sw6 a a1 a2).trans (K0.sw a a1 a2), N6.ents, D6.ents, fun _ => ?_, fun _ => ?_,
        fun k hk => (sfc k hk).trans (K0.ul k hk), fun k hk => (sfd rr k hk).trans (K0.ur k hk),
        fun a a1 a2 => (ubc a a1 a2).trans (K0.bl a a1 a2), fun a a1 a2 => (ubd a a1 a2).trans (K0.br a a1 a2), rl, rr, K0.c0l, K0.c0r⟩
      · rwa [show min ((st + 1 + 1) / 2) nl = st / 2 + 1 by omega]
      · rwa [show min ((st + 1) / 2) nr = min (st / 2) nr by omega]
    · simp only [h0, if_neg (show ¬ (1 = 0) by omega), show (st + 1) % 2 = 0 by omega, Nat.add_zero] at N6 D6 sfc ubc sfd ubd hrd hj
      refine ⟨fun a a1 a2 => (sw6 a a1 a2).trans (K0.sw a a1 a2), D6.ents, N6.ents, fun _ => ?_, fun _ => ?_,
        fun k hk => (sfd rl k hk).trans (K0.ul k hk), fun k hk => (sfc k hk).trans (K0.ur k hk),
        fun a a1 a2 => (ubd a a1 a2).trans (K0.bl a a1 a2), fun a a1 a2 => (ubc a a1 a2).trans (K0.br a a1 a2), rl, rr, K0.c0l, K0.c0r⟩
      · rwa [show min ((st + 1 + 1) / 2) nl = min (st / 2 + 1) nl by omega]
      · rwa [show min ((st + 1) / 2) nr = st / 2 + 1 by omega]
  refine ⟨s6, k1 + k2 + 3 + 1 + k5 + 1, k1 + k2 + 3 + 1 + c5 + 1, by omega,
    ((((run1.trans run2).trans run3).trans run4).trans run5).trans run6, pc6, ?_⟩
  refine ⟨?_, ⟨(rg6 _ (by decide)).trans A5.1.1, (rg6 _ (by decide)).trans A5.1.2⟩, h.regs.trans rg (fun _ h => h) (fun _ h => h),
    fun a ha => (m6 a).trans ((mo5 a ha).trans ((m14 a).trans (h.mem a ha))), h.same.trans SJ,
    jm_markZ h.mark SJ (fun a ha => jm_JA (by omega) hi ha), h.node.frameW hNd FI, (m6 _).trans st5, W6, nmi, K,
    nlX, nrY, by omega⟩
  refine (E4.frameT (fun r hr => rg5 r (by revert hr r; decide)) fun a ha h' h'' => fr5 a ha h'' ?_ ?_).keepC rg6 (by decide) m6
  · rintro ⟨ho, -⟩; have := s54Own_range nds (by omega) ho; omega
  · rw [hs]; omega

-- (JM8)

/-! # Join, more loop: the whole loop (ms 100 → 131) by induction on the fuel -/

/-- At `m2_full` (ms 131). -/
def JE (nds : List (List Node)) (i rd nl nr : Nat) (X Y : List PEnt) (s0 u : MachineState) (F : List PEnt) : Prop :=
  u.pc = ad MB 131 ∧ AtS (s54T nds) u i F.length ∧ ∃ st q, JM nds i rd nl nr X Y s0 u F st q

theorem jm_exit_head {nds : List (List Node)} {i rd nl nr st : Nat} {X Y : List PEnt} {es : List PEnt}
    {q : List (Nat × Nat)} {s0 s : MachineState} (h1 : 2 ≤ i) (hi : i < 412)
    (h : JM nds i rd nl nr X Y s0 s es st q) (hpc : s.pc = ad MB 100) (hn : (s54T nds).cap i ≤ es.length) :
    ∃ t k, k ≤ 11 ∧ SafeSteps s54KgImage s k k t ∧ JE nds i rd nl nr X Y s0 t es := by
  have hNd : (s54T nds).Nd i := ⟨h1, by change i < 2 * 412; omega⟩
  have hlen := h.node.room
  have cpi := (s54_room_le nds hNd).1
  have n1 : (s54T nds).Nd (2 * i) := ⟨by omega, by change _ < 2 * 412; omega⟩
  have n2 : (s54T nds).Nd (2 * i + 1) := ⟨by omega, by change _ < 2 * 412; omega⟩
  have rcl := (s54_room_le nds n1).1
  have rcr := (s54_room_le nds n2).1
  have := h.kv.rl
  have := h.kv.rr
  have := h.nlX
  have := h.nrY
  obtain ⟨e0, ps, hqps, w16, w24, wch⟩ := h.wait
  have hp : hd1 ps < 2 ^ 64 := by
    cases ps with
    | nil => simp [hd1]
    | cons j ps' =>
      simp only [hd1]
      have := h.mi.rng
      simp only [List.map_cons] at hqps
      subst hqps
      have := this _ (List.mem_append_right _ List.mem_cons_self)
      split_ifs at this <;> (dsimp only at this; omega)
  obtain ⟨t, k, hk, run, pc, E, A, rg, m⟩ := jm_head hpc h.env (by omega) hi h.at_ h.node.cnt (by omega) w24 hp
  rw [if_pos hn] at pc
  have S : LzSame nds (JA nds i) s t := LzSame.of_eq m
  refine ⟨t, k, hk, run, pc, A, st, q, E, A.1, h.regs.trans (rpA rg) (fun _ h => h) (fun _ h => h),
    fun a ha => (m a).trans (h.mem a ha), h.same.trans S, jm_markZ h.mark S (fun a ha => jm_JA (by omega) hi ha), h.node.frameZ hNd (fun a _ => m _),
    (m _).trans h.wst, lz_wait_same m h.wait, h.mi, h.kv.fr (by omega) hi (fun _ _ a _ => m _), h.nlX, h.nrY, h.st64⟩

theorem jm_exit_mid {nds : List (List Node)} {i rd nl nr st : Nat} {X Y : List PEnt} {es : List PEnt}
    {s0 s : MachineState} (h1 : 2 ≤ i) (hi : i < 412)
    (h : JM nds i rd nl nr X Y s0 s es st []) (hpc : s.pc = ad MB 100) (hn : es.length < (s54T nds).cap i) (hs : nl + nr ≤ st) :
    ∃ t k, k ≤ 23 ∧ SafeSteps s54KgImage s k k t ∧ JE nds i rd nl nr X Y s0 t es := by
  have hNd : (s54T nds).Nd i := ⟨h1, by change i < 2 * 412; omega⟩
  have hlen := h.node.room
  have cpi := (s54_room_le nds hNd).1
  have n1 : (s54T nds).Nd (2 * i) := ⟨by omega, by change _ < 2 * 412; omega⟩
  have n2 : (s54T nds).Nd (2 * i + 1) := ⟨by omega, by change _ < 2 * 412; omega⟩
  have rcl := (s54_room_le nds n1).1
  have rcr := (s54_room_le nds n2).1
  have := h.kv.rl
  have := h.kv.rr
  have := h.nlX
  have := h.nrY
  have := h.st64
  obtain ⟨e0, ps, hqps, w16, w24, wch⟩ := h.wait
  obtain rfl : ps = [] := by cases ps with | nil => rfl | cons _ _ => simp at hqps
  obtain ⟨s1, k1, hk1, run1, pc1, E1, A1, rg1, m1⟩ := jm_head hpc h.env (by omega) hi h.at_ h.node.cnt (by omega) w24 (by simp [hd1])
  rw [if_neg (by omega), if_pos (by simp [hd1])] at pc1
  obtain ⟨t, k2, hk2, run2, pc2, -, -, rg2, m2⟩ := jm_mid pc1 E1 (by omega) hi A1.1 A1.2.1 ((m1 _).trans h.wst) (by omega)
    ((m1 _).trans h.kv.cl) ((m1 _).trans h.kv.cr) (by omega)
  rw [if_pos hs] at pc2
  have m : ∀ a, t.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have rg : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x24, .x25, .x28, .x29] s t :=
    rg1.trans rg2 (by decide) (by decide)
  have S : LzSame nds (JA nds i) s t := LzSame.of_eq m
  refine ⟨t, k1 + k2, by omega, run1.trans run2, pc2,
    ⟨⟨(rg2 _ (by decide)).trans A1.1.1, (rg2 _ (by decide)).trans A1.1.2⟩, (rg2 _ (by decide)).trans A1.2.1, (rg2 _ (by decide)).trans A1.2.2⟩,
    st, [], E1.keepC rg2 (by decide) m2, ⟨(rg _ (by decide)).trans h.at_.1, (rg _ (by decide)).trans h.at_.2⟩,
    h.regs.trans (rpA rg) (fun _ h => h) (fun _ h => h),
    fun a ha => (m a).trans (h.mem a ha), h.same.trans S, jm_markZ h.mark S (fun a ha => jm_JA (by omega) hi ha), h.node.frameZ hNd (fun a _ => m _),
    (m _).trans h.wst, lz_wait_same m ⟨e0, [], hqps, w16, w24, wch⟩, h.mi, h.kv.fr (by omega) hi (fun _ _ a _ => m _), h.nlX, h.nrY, h.st64⟩

set_option maxHeartbeats 8000000 in
theorem jm_loop {nds : List (List Node)} {c : Ctx} (plain : Signer.Plain c) {i rd nl nr k x : Nat} {l r : PSt}
    {s0 : MachineState} (h1 : 2 ≤ i) (hi : i < 412) (hq : IsAsk (c.ask k x 0) ((s54T nds).hdJ i) (s54T nds).x2) :
    ∀ (fuel : Nat) (es : List PEnt) (st : Nat) (q : List (Nat × Nat)) (s : MachineState),
      JM nds i rd nl nr l.es r.es s0 s es st q → s.pc = ad MB 100 →
      ((s54T nds).cap i - es.length) + (nl + nr - st) ≤ fuel →
      AmtS s (moreP c ((s54T nds).bt (2 * i)) ((s54T nds).cap i) k x l r (l.es.take nl) (r.es.take nr) fuel es st q)
        (cE54 * ((s54T nds).cap i - es.length) + cH54 * (nl + nr - st) + 30)
        fun u F _ m => JE nds i rd nl nr l.es r.es s0 u F ∧ F.length = es.length + m := by
  have hNd : (s54T nds).Nd i := ⟨h1, by change i < 2 * 412; omega⟩
  intro fuel
  induction fuel with
  | zero =>
    intro es st q s h hpc hf
    obtain ⟨t, k, hk, run, J⟩ := jm_exit_head h1 hi h hpc (by omega)
    simp only [moreP]
    exact (AmtS.steps (k1 := 30) (K := 0) run (by omega) (AmtS.pure ⟨J, rfl⟩)).mono (by omega) fun _ _ _ _ _ h => h
  | succ fuel IH =>
    intro es st q s h hpc hf
    simp only [moreP]
    by_cases hn : (s54T nds).cap i ≤ es.length
    · rw [if_pos hn]
      obtain ⟨t, k, hk, run, J⟩ := jm_exit_head h1 hi h hpc hn
      exact (AmtS.steps (k1 := 30) (K := 0) run (by omega) (AmtS.pure ⟨J, rfl⟩)).mono (by omega) fun _ _ _ _ _ h => h
    rw [if_neg hn]
    cases q with
    | cons p q =>
      dsimp only
      refine AmtS.bind (jm_ask plain (by omega) hi hq h hpc (by omega)) (by simp only [cE54, cH54]; omega) ?_
      rintro t e κ m hκ ⟨rfl, pct, Jt⟩
      have hl := Jt.mi.len
      simp only [List.length_append, List.length_singleton] at hl
      refine (IH (es ++ [e]) st q t Jt pct (by simp only [List.length_append, List.length_singleton]; omega)).mono
        (by simp only [List.length_append, List.length_singleton, cE54, cH54]; omega) fun u F _ _ _ ⟨J, hF⟩ => ⟨J, ?_⟩
      simp only [List.length_append, List.length_singleton] at hF; omega
    | nil =>
      dsimp only
      have a1 : (l.es.take nl).length = nl := by rw [List.length_take]; have := h.nlX; omega
      have a2 : (r.es.take nr).length = nr := by rw [List.length_take]; have := h.nrY; omega
      rw [a1, a2]
      by_cases hs : st < nl + nr
      · rw [if_pos hs]
        by_cases hrd : st / 2 < if st % 2 = 0 then nl else nr
        · obtain ⟨t, k', cyc, hk, run, pct, Jt⟩ := jm_rdr h1 hi h hpc (by omega) hs hrd
          exact (AmtS.steps (k1 := 110) run hk (IH es (st + 1) _ t Jt pct (by omega))).mono
            (by simp only [cE54, cH54]; omega) fun _ _ _ _ _ h => h
        · obtain ⟨t, k', hk, run, pct, Jt⟩ := jm_skip h1 hi h hpc (by omega) hs hrd
          exact (AmtS.steps (k1 := 110) run (by omega) (IH es (st + 1) _ t Jt pct (by omega))).mono
            (by simp only [cE54, cH54]; omega) fun _ _ _ _ _ h => h
      · rw [if_neg hs]
        obtain ⟨t, k', hk, run, J⟩ := jm_exit_mid h1 hi h hpc (by omega) (by omega)
        exact (AmtS.steps (k1 := 30) (K := 0) run (by omega) (AmtS.pure ⟨J, rfl⟩)).mono (by omega) fun _ _ _ _ _ h => h

-- (JU1)

shrincs_block uA0 := symRun {} ((CODE_ms_search.drop 131).take 1) 0x1000#64 1
shrincs_block uA := symRun {} ((CODE_ms_search.drop 132).take 6) 0x1000#64 6
shrincs_block uZ := symRun {} ((CODE_ms_search.drop 138).take 3) 0x1000#64 3
shrincs_block uC := symRun {} ((CODE_ms_search.drop 142).take 7) 0x1000#64 7
shrincs_block uE1 := symRun {} ((CODE_ms_search.drop 163).take 1) 0x1000#64 1
shrincs_block uL := symRun {} ((CODE_ms_search.drop 150).take 10) 0x1000#64 10
shrincs_block uD := symRun {} ((CODE_ms_search.drop 160).take 2) 0x1000#64 2
shrincs_block uE := symRun {} ((CODE_ms_search.drop 163).take 2) 0x1000#64 2
shrincs_block uLb := symRun {} ((CODE_ms_search.drop 149).take 1) 0x1000#64 1
shrincs_block uE4 := symRun {} ((CODE_ms_search.drop 164).take 1) 0x1000#64 1
shrincs_block uF := symRun {} ((CODE_ms_search.drop 165).take 1) 0x1000#64 1
shrincs_block uG := symRun {} ((CODE_ms_search.drop 167).take 1) 0x1000#64 1
shrincs_block uH := symRun {} ((CODE_ms_search.drop 169).take 3) 0x1000#64 3
shrincs_block uH2 := symRun {} ((CODE_ms_search.drop 172).take 1) 0x1000#64 1
shrincs_block uI := symRun {} ((CODE_ms_search.drop 173).take 1) 0x1000#64 1
shrincs_block uJ := symRun {} ((CODE_ms_search.drop 175).take 2) 0x1000#64 2
shrincs_block uK := symRun {} ((CODE_ms_search.drop 178).take 3) 0x1000#64 3
shrincs_block uY := symRun {} ((CODE_ms_search.drop 181).take 2) 0x1000#64 2
shrincs_block uY2 := symRun {} ((CODE_ms_search.drop 184).take 1) 0x1000#64 1
shrincs_block uM := symRun {} ((CODE_ms_search.drop 185).take 5) 0x1000#64 5
shrincs_block uM2 := symRun {} ((CODE_ms_search.drop 190).take 4) 0x1000#64 4
shrincs_block uN := symRun {} ((CODE_ms_search.drop 195).take 4) 0x1000#64 4
shrincs_block uP := symRun {} ((CODE_ms_search.drop 200).take 1) 0x1000#64 1
shrincs_block uQ := symRun {} ((CODE_ms_search.drop 202).take 1) 0x1000#64 1
shrincs_block uR := symRun {} ((CODE_ms_search.drop 203).take 6) 0x1000#64 6
shrincs_block uS := symRun {} ((CODE_ms_search.drop 209).take 1) 0x1000#64 1
shrincs_block uT := symRun {} ((CODE_ms_search.drop 212).take 1) 0x1000#64 1
shrincs_block uU := symRun {} ((CODE_ms_search.drop 213).take 1) 0x1000#64 1
shrincs_block uV := symRun {} ((CODE_ms_search.drop 215).take 2) 0x1000#64 2



theorem ju_bA0 (s : MachineState) (hpc : s.pc = ad MB 131) (hv : safeAccessValid (s.getReg .x24 + 8#64) 8 = true) :
    ∃ t, SafeSteps s54KgImage s 1 1 t ∧ t.pc = ad MB 132 ∧ RegsPreserved [] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x24 + 8#64 then s.getReg .x25 else s.getMem a := by
  refine ⟨_, symRun_safe_reloc uA0 rfl (CodeAt.sub codeAt_ms_search 131 1 (by decide)) s hpc ?_, ?_,
    SymState.regsPreserved rfl s _, fun a => ?_⟩
  · simp only [Result.obligsSafe, uA0.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval]; exact hv
  · rw [SymState.toState_pc]; dsimp only [uA0.res, E.eval]; exact bv_reloc_off MB _ _ _ rfl
  · simp only [SymState.toState_getMem, uA0.res, memEval, Addr.eval, E.eval, BinOp.eval]
    by_cases h : a = s.getReg .x24 + 8#64 <;> simp [h]

theorem ju_bA (s : MachineState) (hpc : s.pc = ad MB 132)
    (hv : safeAccessValid (s.getReg .x22 + s.getReg .x8 <<< ((6#64 : Word).toNat % 64)) 8 = true) :
    ∃ t, LzBlk 6 138 [.x5, .x6] s t ∧
      t.getReg .x5 = s.getMem (s.getReg .x22 + s.getReg .x8 <<< ((6#64 : Word).toNat % 64)) <<< ((3#64 : Word).toNat % 64) + 1146880#64 ∧
      t.getReg .x6 = 1146880#64 := by
  refine ⟨_, ⟨symRun_safe_reloc uA rfl (CodeAt.sub codeAt_ms_search 132 6 (by decide)) s hpc (by
    simp only [Result.obligsSafe, uA.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
    exact hv), ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩, ?_, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [uA.res, E.eval]; exact bv_reloc_off MB _ _ _ rfl
  · simp only [SymState.toState_getReg, uA.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]
  · simp only [SymState.toState_getReg, uA.res, RegFile.get, E.eval, BinOp.eval]

theorem ju_bZ (s : MachineState) (hpc : s.pc = ad MB 138) (hv : safeAccessValid (s.getReg .x6) 8 = true) :
    ∃ t, SafeSteps s54KgImage s 3 3 t ∧ t.pc = ad MB (if (s.getReg .x6 + 8#64).toNat < (s.getReg .x5).toNat then 138 else 141) ∧
      RegsPreserved [.x6] s t ∧ t.getReg .x6 = s.getReg .x6 + 8#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x6 then 0#64 else s.getMem a := by
  refine ⟨_, symRun_safe_reloc uZ rfl (CodeAt.sub codeAt_ms_search 138 3 (by decide)) s hpc ?_, ?_,
    SymState.regsPreserved rfl s _, ?_, fun a => ?_⟩
  · simp only [Result.obligsSafe, uZ.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]; exact hv
  · rw [SymState.toState_pc]; dsimp only [uZ.res, E.eval, BinOp.eval, CmpOp.eval]; exact pcT (cU _ _) rfl rfl
  · simp only [SymState.toState_getReg, uZ.res, RegFile.get, E.eval, BinOp.eval]
  · simp only [SymState.toState_getMem, uZ.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]

theorem ju_bC (s : MachineState) (hpc : s.pc = ad MB 142) :
    ∃ t c, SafeSteps s54KgImage s 7 c t ∧ t.pc = ad MB 149 ∧
      RegsPreserved [.x5, .x6, .x7, .x30, .x31] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x5 = s.getReg .x25 ∧ t.getReg .x6 = s.getReg .x13 + s.getReg .x25 * s.getReg .x18 ∧
      t.getReg .x30 = s.getReg .x25 <<< ((3#64 : Word).toNat % 64) + 1515520#64 ∧ t.getReg .x31 = 1146880#64 := by
  refine ⟨_, _, symRun_safe_reloc uC rfl (CodeAt.sub codeAt_ms_search 142 7 (by decide)) s hpc (by trivial), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [uC.res, E.eval]; exact bv_reloc_off MB _ _ _ rfl
  all_goals simp only [SymState.toState_getReg, uC.res, RegFile.get, E.eval, BinOp.eval]

theorem ju_bE1 (s : MachineState) (hpc : s.pc = ad MB 163) (v1 : (s.getReg .x5).toNat % 8 = 0)
    (v2 : safeAccessValid (s.getReg .x5) 4 = true) :
    ∃ t, LzBlk 1 164 [.x27] s t ∧ t.getReg .x27 = (UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x5)) := by
  refine ⟨_, ⟨symRun_safe_reloc uE1 rfl (CodeAt.sub codeAt_ms_search 163 1 (by decide)) s hpc (by
    simp only [Result.obligsSafe, uE1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
    exact ⟨v1, v2⟩), ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [uE1.res, E.eval]; exact bv_reloc_off MB _ _ _ rfl
  · simp only [SymState.toState_getReg, uE1.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]

theorem ju_bLb (s : MachineState) (hpc : s.pc = ad MB 149) :
    ∃ t, LzBlk 1 (if s.getReg .x5 = 0#64 then 160 else 150) [] s t := by
  refine ⟨_, ⟨symRun_safe_reloc uLb rfl (CodeAt.sub codeAt_ms_search 149 1 (by decide)) s hpc (by trivial), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩⟩
  rw [SymState.toState_pc]; dsimp only [uLb.res, E.eval, BinOp.eval, CmpOp.eval]; exact pcT (cE _ _) rfl rfl

theorem ju_bL (s : MachineState) (hpc : s.pc = ad MB 150) {w e : Word}
    (hw : s.getMem (s.getReg .x6 + 18446744073709551608#64) = w)
    (he : s.getReg .x31 + (UnOp.ld LoadKind.hu 0).eval w <<< ((3#64 : Word).toNat % 64) = e)
    (v1 : safeAccessValid (s.getReg .x30 + 18446744073709551608#64) 8 = true) (v2 : safeAccessValid e 8 = true)
    (v3 : (s.getReg .x6).toNat % 8 = 0) (v4 : safeAccessValid (s.getReg .x6 + 18446744073709551608#64) 2 = true) :
    ∃ t, SafeSteps s54KgImage s 10 10 t ∧ t.pc = ad MB 149 ∧ RegsPreserved [.x5, .x6, .x28, .x29, .x30] s t ∧
      t.getReg .x5 = s.getReg .x5 + 18446744073709551615#64 ∧ t.getReg .x6 = s.getReg .x6 + 18446744073709551592#64 ∧
      t.getReg .x30 = s.getReg .x30 + 18446744073709551608#64 ∧
      ∀ a, t.getMem a = if a = e then s.getReg .x5 else if a = s.getReg .x30 + 18446744073709551608#64 then s.getMem e else s.getMem a := by
  refine ⟨_, symRun_safe_reloc uL rfl (CodeAt.sub codeAt_ms_search 150 10 (by decide)) s hpc ?_, ?_,
    SymState.regsPreserved rfl s _, ?_, ?_, ?_, fun a => ?_⟩
  · simp only [Result.obligsSafe, uL.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, hw, he]
    exact ⟨v1, v2, v3, v4⟩
  · rw [SymState.toState_pc]; dsimp only [uL.res, E.eval]; exact bv_reloc_off MB _ _ _ rfl
  · simp only [SymState.toState_getReg, uL.res, RegFile.get, E.eval, BinOp.eval]
  · simp only [SymState.toState_getReg, uL.res, RegFile.get, E.eval, BinOp.eval]
  · simp only [SymState.toState_getReg, uL.res, RegFile.get, E.eval, BinOp.eval]
  · simp only [SymState.toState_getMem, uL.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, hw, he]


theorem ju_bD (s : MachineState) (hpc : s.pc = ad MB 160) :
    ∃ t, LzBlk 2 162 [.x26, .x28] s t ∧ t.getReg .x26 = 0#64 ∧ t.getReg .x28 = s.getReg .x8 <<< ((1#64 : Word).toNat % 64) := by
  refine ⟨_, ⟨symRun_safe_reloc uD rfl (CodeAt.sub codeAt_ms_search 160 2 (by decide)) s hpc (by trivial), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩, ?_, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [uD.res, E.eval]; exact bv_reloc_off MB _ _ _ rfl
  all_goals simp only [SymState.toState_getReg, uD.res, RegFile.get, E.eval, BinOp.eval]

theorem ju_bE (s : MachineState) (hpc : s.pc = ad MB 163) (v1 : (s.getReg .x5).toNat % 8 = 0)
    (v2 : safeAccessValid (s.getReg .x5) 4 = true) :
    ∃ t, LzBlk 2 (if (UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x5)) = 0#64 then 217 else 165) [.x27] s t ∧
      t.getReg .x27 = (UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x5)) := by
  refine ⟨_, ⟨symRun_safe_reloc uE rfl (CodeAt.sub codeAt_ms_search 163 2 (by decide)) s hpc (by
    simp only [Result.obligsSafe, uE.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
    exact ⟨v1, v2⟩), ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [uE.res, E.eval, BinOp.eval, CmpOp.eval]; exact pcT (cE _ _) rfl rfl
  · simp only [SymState.toState_getReg, uE.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]

theorem ju_bE4 (s : MachineState) (hpc : s.pc = ad MB 164) :
    ∃ t, LzBlk 1 (if s.getReg .x27 = 0#64 then 217 else 165) [] s t := by
  refine ⟨_, ⟨symRun_safe_reloc uE4 rfl (CodeAt.sub codeAt_ms_search 164 1 (by decide)) s hpc (by trivial), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩⟩
  rw [SymState.toState_pc]; dsimp only [uE4.res, E.eval, BinOp.eval, CmpOp.eval]; exact pcT (cE _ _) rfl rfl

theorem ju_bF (s : MachineState) (hpc : s.pc = ad MB 165) : ∃ t, LzBlk 1 166 [.x14] s t ∧ t.getReg .x14 = 1#64 := by
  refine ⟨_, ⟨symRun_safe_reloc uF rfl (CodeAt.sub codeAt_ms_search 165 1 (by decide)) s hpc (by trivial), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [uF.res, E.eval]; exact bv_reloc_off MB _ _ _ rfl
  · simp only [SymState.toState_getReg, uF.res, RegFile.get, E.eval, BinOp.eval]

theorem ju_bS (s : MachineState) (hpc : s.pc = ad MB 209) : ∃ t, LzBlk 1 210 [.x14] s t ∧ t.getReg .x14 = 0#64 := by
  refine ⟨_, ⟨symRun_safe_reloc uS rfl (CodeAt.sub codeAt_ms_search 209 1 (by decide)) s hpc (by trivial), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [uS.res, E.eval]; exact bv_reloc_off MB _ _ _ rfl
  · simp only [SymState.toState_getReg, uS.res, RegFile.get, E.eval, BinOp.eval]

theorem ju_bG (s : MachineState) (hpc : s.pc = ad MB 167) :
    ∃ t, LzBlk 1 168 [.x10] s t ∧ t.getReg .x10 = s.getReg .x27 + 18446744073709551615#64 := by
  refine ⟨_, ⟨symRun_safe_reloc uG rfl (CodeAt.sub codeAt_ms_search 167 1 (by decide)) s hpc (by trivial), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [uG.res, E.eval]; exact bv_reloc_off MB _ _ _ rfl
  · simp only [SymState.toState_getReg, uG.res, RegFile.get, E.eval, BinOp.eval]

theorem ju_bU (s : MachineState) (hpc : s.pc = ad MB 213) :
    ∃ t, LzBlk 1 214 [.x10] s t ∧ t.getReg .x10 = s.getReg .x27 + 18446744073709551615#64 := by
  refine ⟨_, ⟨symRun_safe_reloc uU rfl (CodeAt.sub codeAt_ms_search 213 1 (by decide)) s hpc (by trivial), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [uU.res, E.eval]; exact bv_reloc_off MB _ _ _ rfl
  · simp only [SymState.toState_getReg, uU.res, RegFile.get, E.eval, BinOp.eval]

theorem ju_bH (s : MachineState) (hpc : s.pc = ad MB 169) :
    ∃ t, LzBlk 3 (if ¬ (s.getReg .x8 <<< ((1#64 : Word).toNat % 64)).toNat < (s.getReg .x23).toNat then 173 else 172) [.x5, .x31] s t ∧
      t.getReg .x31 = 0#64 := by
  refine ⟨_, ⟨symRun_safe_reloc uH rfl (CodeAt.sub codeAt_ms_search 169 3 (by decide)) s hpc (by trivial), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [uH.res, E.eval, BinOp.eval, CmpOp.eval]; exact pcT (cV _ _) rfl rfl
  · simp only [SymState.toState_getReg, uH.res, RegFile.get, E.eval, BinOp.eval]

theorem ju_bH2 (s : MachineState) (hpc : s.pc = ad MB 172) (hv : safeAccessValid (s.getReg .x9 + 88#64) 8 = true) :
    ∃ t, LzBlk 1 173 [.x31] s t ∧ t.getReg .x31 = s.getMem (s.getReg .x9 + 88#64) := by
  refine ⟨_, ⟨symRun_safe_reloc uH2 rfl (CodeAt.sub codeAt_ms_search 172 1 (by decide)) s hpc (by
    simp only [Result.obligsSafe, uH2.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval]; exact hv), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [uH2.res, E.eval]; exact bv_reloc_off MB _ _ _ rfl
  · simp only [SymState.toState_getReg, uH2.res, RegFile.get, E.eval, BinOp.eval]

theorem ju_bI (s : MachineState) (hpc : s.pc = ad MB 173) : ∃ t, LzBlk 1 174 [.x5] s t ∧ t.getReg .x5 = s.getReg .x10 := by
  refine ⟨_, ⟨symRun_safe_reloc uI rfl (CodeAt.sub codeAt_ms_search 173 1 (by decide)) s hpc (by trivial), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [uI.res, E.eval]; exact bv_reloc_off MB _ _ _ rfl
  · simp only [SymState.toState_getReg, uI.res, RegFile.get, E.eval, BinOp.eval]

theorem ju_bJ (s : MachineState) (hpc : s.pc = ad MB 175) :
    ∃ t, LzBlk 2 177 [.x28] s t ∧ t.getReg .x28 = s.getReg .x8 <<< ((1#64 : Word).toNat % 64) + 1#64 := by
  refine ⟨_, ⟨symRun_safe_reloc uJ rfl (CodeAt.sub codeAt_ms_search 175 2 (by decide)) s hpc (by trivial), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [uJ.res, E.eval]; exact bv_reloc_off MB _ _ _ rfl
  · simp only [SymState.toState_getReg, uJ.res, RegFile.get, E.eval, BinOp.eval]

theorem ju_bK (s : MachineState) (hpc : s.pc = ad MB 178) (v1 : safeAccessValid (s.getReg .x2 + 112#64) 8 = true)
    (v2 : (s.getReg .x5 + s.getReg .x30).toNat % 8 = 0) (v3 : safeAccessValid (s.getReg .x5 + s.getReg .x30) 4 = true) :
    ∃ t, SafeSteps s54KgImage s 3 3 t ∧ t.pc = ad MB 181 ∧ RegsPreserved [.x5] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 112#64 then (UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x5 + s.getReg .x30))
        else s.getMem a := by
  refine ⟨_, symRun_safe_reloc uK rfl (CodeAt.sub codeAt_ms_search 178 3 (by decide)) s hpc ?_, ?_,
    SymState.regsPreserved rfl s _, fun a => ?_⟩
  · simp only [Result.obligsSafe, uK.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
    exact ⟨v1, v2, v3⟩
  · rw [SymState.toState_pc]; dsimp only [uK.res, E.eval]; exact bv_reloc_off MB _ _ _ rfl
  · simp only [SymState.toState_getMem, uK.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
    by_cases h : a = s.getReg .x2 + 112#64 <;> simp [h]

theorem ju_bY (s : MachineState) (hpc : s.pc = ad MB 181) (hv : safeAccessValid (s.getReg .x2 + 112#64) 8 = true) :
    ∃ t, LzBlk 2 (if s.getMem (s.getReg .x2 + 112#64) = 0#64 then 209 else 183) [.x7] s t ∧
      t.getReg .x7 = s.getMem (s.getReg .x2 + 112#64) := by
  refine ⟨_, ⟨symRun_safe_reloc uY rfl (CodeAt.sub codeAt_ms_search 181 2 (by decide)) s hpc (by
    simp only [Result.obligsSafe, uY.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval]; exact hv), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [uY.res, E.eval, BinOp.eval, CmpOp.eval]; exact pcT (cE _ _) rfl rfl
  · simp only [SymState.toState_getReg, uY.res, RegFile.get, E.eval, BinOp.eval]

theorem ju_bY2 (s : MachineState) (hpc : s.pc = ad MB 184) :
    ∃ t, LzBlk 1 (if s.getReg .x26 = s.getReg .x5 then 209 else 185) [] s t := by
  refine ⟨_, ⟨symRun_safe_reloc uY2 rfl (CodeAt.sub codeAt_ms_search 184 1 (by decide)) s hpc (by trivial), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩⟩
  rw [SymState.toState_pc]; dsimp only [uY2.res, E.eval, BinOp.eval, CmpOp.eval]; exact pcT (cE _ _) rfl rfl

theorem ju_bT (s : MachineState) (hpc : s.pc = ad MB 212) :
    ∃ t, LzBlk 1 (if s.getReg .x26 = s.getReg .x5 then 217 else 213) [] s t := by
  refine ⟨_, ⟨symRun_safe_reloc uT rfl (CodeAt.sub codeAt_ms_search 212 1 (by decide)) s hpc (by trivial), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩⟩
  rw [SymState.toState_pc]; dsimp only [uT.res, E.eval, BinOp.eval, CmpOp.eval]; exact pcT (cE _ _) rfl rfl

theorem ju_bM (s : MachineState) (hpc : s.pc = ad MB 185) (hv : safeAccessValid (s.getReg .x2 + 128#64) 8 = true) :
    ∃ t, SafeSteps s54KgImage s 5 5 t ∧ t.pc = ad MB 190 ∧ RegsPreserved [.x6, .x10, .x11] s t ∧
      t.getReg .x10 = s.getReg .x27 + 18446744073709551615#64 ∧ t.getReg .x11 = s.getReg .x7 + 18446744073709551615#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 128#64 then
        (s.getReg .x27 + 18446744073709551615#64) ||| (s.getReg .x7 + 18446744073709551615#64) <<< ((16#64 : Word).toNat % 64)
        else s.getMem a := by
  refine ⟨_, symRun_safe_reloc uM rfl (CodeAt.sub codeAt_ms_search 185 5 (by decide)) s hpc ?_, ?_,
    SymState.regsPreserved rfl s _, ?_, ?_, fun a => ?_⟩
  · simp only [Result.obligsSafe, uM.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval]; exact hv
  · rw [SymState.toState_pc]; dsimp only [uM.res, E.eval]; exact bv_reloc_off MB _ _ _ rfl
  · simp only [SymState.toState_getReg, uM.res, RegFile.get, E.eval, BinOp.eval]
  · simp only [SymState.toState_getReg, uM.res, RegFile.get, E.eval, BinOp.eval]
  · simp only [SymState.toState_getMem, uM.res, memEval, Addr.eval, E.eval, BinOp.eval]
    by_cases h : a = s.getReg .x2 + 128#64 <;> simp [h]

theorem ju_bM2 (s : MachineState) (hpc : s.pc = ad MB 190)
    (hv : safeAccessValid (s.getReg .x11 <<< ((3#64 : Word).toNat % 64) + 1196032#64) 8 = true) :
    ∃ t, LzBlk 4 194 [.x5, .x6] s t ∧ t.getReg .x5 = s.getMem (s.getReg .x11 <<< ((3#64 : Word).toNat % 64) + 1196032#64) := by
  refine ⟨_, ⟨symRun_safe_reloc uM2 rfl (CodeAt.sub codeAt_ms_search 190 4 (by decide)) s hpc (by
    simp only [Result.obligsSafe, uM2.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval]; exact hv), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [uM2.res, E.eval]; exact bv_reloc_off MB _ _ _ rfl
  · simp only [SymState.toState_getReg, uM2.res, RegFile.get, E.eval, BinOp.eval]

theorem ju_bN (s : MachineState) (hpc : s.pc = ad MB 195) (v1 : safeAccessValid (s.getReg .x2 + 112#64) 8 = true)
    (v2 : (s.getReg .x11).toNat % 8 = 0) (v3 : safeAccessValid (s.getReg .x11 + 22#64) 2 = true) :
    ∃ t, SafeSteps s54KgImage s 4 4 t ∧ t.pc = ad MB (if s.getReg .x5 = 0#64 then 199 else 203) ∧ RegsPreserved [.x6] s t ∧
      t.getReg .x6 = s.getReg .x5 + 18446744073709551615#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 112#64 then (UnOp.ld LoadKind.hu 6).eval (s.getMem (s.getReg .x11 + 16#64))
        else s.getMem a := by
  refine ⟨_, symRun_safe_reloc uN rfl (CodeAt.sub codeAt_ms_search 195 4 (by decide)) s hpc ?_, ?_,
    SymState.regsPreserved rfl s _, ?_, fun a => ?_⟩
  · simp only [Result.obligsSafe, uN.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval]
    exact ⟨v1, v2, v3⟩
  · rw [SymState.toState_pc]; dsimp only [uN.res, E.eval, BinOp.eval, CmpOp.eval]; exact pcF (cN _ _) rfl rfl
  · simp only [SymState.toState_getReg, uN.res, RegFile.get, E.eval, BinOp.eval]
  · simp only [SymState.toState_getMem, uN.res, memEval, Addr.eval, E.eval, BinOp.eval]
    by_cases h : a = s.getReg .x2 + 112#64 <;> simp [h]

theorem ju_bP (s : MachineState) (hpc : s.pc = ad MB 200) (hv : safeAccessValid (s.getReg .x2 + 128#64) 8 = true) :
    ∃ t, LzBlk 1 201 [.x12] s t ∧ t.getReg .x12 = s.getMem (s.getReg .x2 + 128#64) := by
  refine ⟨_, ⟨symRun_safe_reloc uP rfl (CodeAt.sub codeAt_ms_search 200 1 (by decide)) s hpc (by
    simp only [Result.obligsSafe, uP.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval]; exact hv), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [uP.res, E.eval]; exact bv_reloc_off MB _ _ _ rfl
  · simp only [SymState.toState_getReg, uP.res, RegFile.get, E.eval, BinOp.eval]

theorem ju_bQ (s : MachineState) (hpc : s.pc = ad MB 202) :
    ∃ t, LzBlk 1 203 [.x6] s t ∧ t.getReg .x6 = s.getReg .x25 + 18446744073709551615#64 := by
  refine ⟨_, ⟨symRun_safe_reloc uQ rfl (CodeAt.sub codeAt_ms_search 202 1 (by decide)) s hpc (by trivial), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [uQ.res, E.eval]; exact bv_reloc_off MB _ _ _ rfl
  · simp only [SymState.toState_getReg, uQ.res, RegFile.get, E.eval, BinOp.eval]

theorem ju_bR (s : MachineState) (hpc : s.pc = ad MB 203)
    (hv : safeAccessValid (s.getReg .x26 <<< ((3#64 : Word).toNat % 64) + 1245184#64) 8 = true) :
    ∃ t, SafeSteps s54KgImage s 6 6 t ∧ t.pc = ad MB 181 ∧ RegsPreserved [.x5, .x7, .x26] s t ∧
      t.getReg .x26 = s.getReg .x26 + 1#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x26 <<< ((3#64 : Word).toNat % 64) + 1245184#64 then s.getReg .x6 else s.getMem a := by
  refine ⟨_, symRun_safe_reloc uR rfl (CodeAt.sub codeAt_ms_search 203 6 (by decide)) s hpc ?_, ?_,
    SymState.regsPreserved rfl s _, ?_, fun a => ?_⟩
  · simp only [Result.obligsSafe, uR.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval]; exact hv
  · rw [SymState.toState_pc]; dsimp only [uR.res, E.eval]; exact bv_reloc_off MB _ _ _ rfl
  · simp only [SymState.toState_getReg, uR.res, RegFile.get, E.eval, BinOp.eval]
  · simp only [SymState.toState_getMem, uR.res, memEval, Addr.eval, E.eval, BinOp.eval]
    by_cases h : a = s.getReg .x26 <<< ((3#64 : Word).toNat % 64) + 1245184#64 <;> simp [h]

theorem ju_bV (s : MachineState) (hpc : s.pc = ad MB 215) (v1 : (s.getReg .x10).toNat % 8 = 0)
    (v2 : safeAccessValid (s.getReg .x10 + 22#64) 2 = true) :
    ∃ t, LzBlk 2 164 [.x27] s t ∧ t.getReg .x27 = (UnOp.ld LoadKind.hu 6).eval (s.getMem (s.getReg .x10 + 16#64)) := by
  refine ⟨_, ⟨symRun_safe_reloc uV rfl (CodeAt.sub codeAt_ms_search 215 2 (by decide)) s hpc (by
    simp only [Result.obligsSafe, uV.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval]
    exact ⟨v1, v2⟩), ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [uV.res, E.eval]; exact bv_reloc_off MB _ _ _ rfl
  · simp only [SymState.toState_getReg, uV.res, RegFile.get, E.eval, BinOp.eval]

-- (JU2)

/-! # Join, use phase: the head (ms 131–163) -/

theorem ju_hu0 (w : Word) : ((UnOp.ld LoadKind.hu 0).eval w).toNat = w.toNat % 2 ^ 16 := by
  show ((extractHalfword w (0 / 2)).zeroExtend 64).toNat = _
  rw [extractHalfword_zeroExtend_toNat]; simp

/-- The clearing loop (ms 138–140). -/
theorem ju_zl : ∀ (d k : Nat) (s : MachineState) {n : Nat}, k + d + 1 = n → n ≤ 6144 → s.pc = ad MB 138 →
    s.getReg .x6 = BitVec.ofNat 64 (aHL + 8 * k) → s.getReg .x5 = BitVec.ofNat 64 (aHL + 8 * n) →
    ∃ t, SafeSteps s54KgImage s (3 * (d + 1)) (3 * (d + 1)) t ∧ t.pc = ad MB 141 ∧ RegsPreserved [.x6] s t ∧
      (∀ j, k ≤ j → j < n → t.getMem (BitVec.ofNat 64 (aHL + 8 * j)) = 0#64) ∧ MemEqOutside [(aHL + 8 * k, aHL + 8 * n)] s t
  | d, k, s, n, hn, h6k, hpc, h6, h5 => by
    have hM : MEMORY_BYTES = 2 ^ 24 := rfl
    have q1 : aHL = 0x118000 := rfl
    obtain ⟨t, run, pc, regs, x6, mem⟩ := ju_bZ s hpc (by rw [h6]; exact ok_lo (by omega) (by simp only [VM_LO]; omega))
    rw [h6, ad8, h5, tn (by omega), tn (by omega)] at pc
    rw [h6, ad8] at x6
    rw [h6] at mem
    have keep : ∀ x, x < MEMORY_BYTES → x ≠ aHL + 8 * k → t.getMem (BitVec.ofNat 64 x) = s.getMem (BitVec.ofNat 64 x) := fun x hx hne => by
      rw [mem, if_neg (ne' (by omega) (by omega) hne)]
    have z0 : t.getMem (BitVec.ofNat 64 (aHL + 8 * k)) = 0#64 := by rw [mem, if_pos rfl]
    cases d with
    | zero =>
      rw [if_neg (by omega)] at pc
      refine ⟨t, run, pc, regs, fun j hj hj' => by obtain rfl : j = k := by omega
                                                   exact z0, fun x hx => (mem x).trans ?_⟩
      rw [if_neg]
      rintro rfl
      have := hx _ List.mem_cons_self
      rw [tn (by omega)] at this; dsimp only at this; omega
    | succ d =>
      rw [if_pos (by omega)] at pc
      obtain ⟨u, run2, pc2, regs2, z2, o2⟩ := ju_zl d (k + 1) t (by omega) h6k pc
        (by rw [x6]; congr 1) ((regs .x5 (by decide)).trans h5)
      refine ⟨u, by rw [show 3 * (d + 1 + 1) = 3 + 3 * (d + 1) by ring]; exact run.trans run2, pc2,
        regs.trans regs2 (fun _ h => h) (fun _ h => h), fun j hj hj' => ?_, fun x hx => ?_⟩
      · rcases Nat.eq_or_lt_of_le hj with rfl | hj
        · rw [o2 _ (fun r hr => by
            rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega), z0]
        · exact z2 j hj hj'
      · have a1 := hx _ List.mem_cons_self
        rw [o2 x (fun r hr => by rw [List.mem_singleton.mp hr]; dsimp only at a1 ⊢; omega), mem, if_neg]
        rintro rfl; rw [tn (by omega)] at a1; dsimp only at a1; omega


/-- The table of entries by left index (ms 149–159), from the last entry to the first. -/
theorem ju_hl {F : List PEnt} {eb nx : Nat} (e8 : eb % 8 = 0) (e0 : 0x190000 ≤ eb) (eB : eb + 24 * F.length ≤ VM_LO)
    (hnx : nx ≤ 6144) (hF : F.length ≤ 11264) (hli : ∀ e ∈ F, e.li < nx) :
    ∀ (m : Nat) (s : MachineState), m ≤ F.length → s.pc = ad MB 149 → s.getReg .x5 = BitVec.ofNat 64 m →
      s.getReg .x6 = BitVec.ofNat 64 (eb + 24 * m) → s.getReg .x30 = BitVec.ofNat 64 (aHN + 8 * m) →
      s.getReg .x31 = BitVec.ofNat 64 aHL → Lws s eb F → HlI s F nx m →
      ∃ t, SafeSteps s54KgImage s (11 * m + 1) (11 * m + 1) t ∧ t.pc = ad MB 160 ∧
        RegsPreserved [.x5, .x6, .x28, .x29, .x30] s t ∧ HlI t F nx 0 ∧
        MemEqOutside [(aHL, aHL + 8 * nx), (aHN, aHN + 8 * F.length)] s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hV : VM_LO = 0xf80000 := rfl
  have q1 : aHL = 0x118000 := rfl
  have q3 : aHN = 0x172000 := rfl
  intro m
  induction m with
  | zero =>
    intro s _ hpc r5 _ _ _ _ hI
    obtain ⟨t, h⟩ := ju_bLb s hpc
    rw [r5, if_pos rfl] at h
    refine ⟨t, h.run, h.pc, fun r _ => h.regs r (by simp), fun x hx => ?_, fun a _ => h.mem a⟩
    rw [h.mem]; exact (hI x hx).congr fun j _ => h.mem _
  | succ m ih =>
    intro s hm hpc r5 r6 r30 r31 hL hI
    obtain ⟨s1, h1⟩ := ju_bLb s hpc
    rw [r5, if_neg (fun e => by have := congrArg BitVec.toNat e; rw [tn (by omega)] at this; simp at this)] at h1
    obtain ⟨l1, l2, l3⟩ := hL m (by omega)
    set x0 := (F.getD m default).li with hx0
    have hx : x0 < nx := hli _ (by rw [List.getD_eq_getElem _ _ (by omega : m < F.length)]; exact List.getElem_mem _)
    have a6 : s1.getReg .x6 + 18446744073709551608#64 = BitVec.ofNat 64 (eb + 24 * m + 16) := by
      rw [h1.regs .x6 (by decide), r6, show eb + 24 * (m + 1) = eb + 24 * m + 16 + 8 by ring]; exact sub8 _ (by decide)
    have a30 : s1.getReg .x30 + 18446744073709551608#64 = BitVec.ofNat 64 (aHN + 8 * m) := by
      rw [h1.regs .x30 (by decide), r30, show aHN + 8 * (m + 1) = aHN + 8 * m + 8 by ring]; exact sub8 _ (by decide)
    have ae : s1.getReg .x31 + (UnOp.ld LoadKind.hu 0).eval (s.getMem (BitVec.ofNat 64 (eb + 24 * m + 16))) <<< ((3#64 : Word).toNat % 64) =
        BitVec.ofNat 64 (aHL + 8 * x0) := by
      have hv : (UnOp.ld LoadKind.hu 0).eval (s.getMem (BitVec.ofNat 64 (eb + 24 * m + 16))) = BitVec.ofNat 64 x0 := by
        apply BitVec.eq_of_toNat_eq; rw [ju_hu0, tn (by omega)]; unfold Sr.lw at l1; omega
      rw [h1.regs .x31 (by decide), r31, hv, show (3#64 : Word).toNat % 64 = 3 from rfl, shl_nat _ _ 3 (by decide)]; norm_num
    obtain ⟨t, run2, pc2, rg2, t5, t6, t30, m2⟩ := ju_bL s1 h1.pc (w := s.getMem (BitVec.ofNat 64 (eb + 24 * m + 16)))
      (e := BitVec.ofNat 64 (aHL + 8 * x0)) (by rw [a6, h1.mem]) ae
      (by rw [a30]; exact ok_lo (by omega) (by omega)) (ok_lo (by omega) (by omega))
      (by rw [h1.regs .x6 (by decide), r6, tn (by omega)]; omega) (by rw [a6]; exact ok_sub_lo (by omega) (by omega))
    rw [a30, h1.regs .x5 (by decide), r5] at m2
    have nHN : ∀ j < F.length, j ≠ m → t.getMem (BitVec.ofNat 64 (aHN + 8 * j)) = s.getMem (BitVec.ofNat 64 (aHN + 8 * j)) := fun x h h' => by
      rw [m2, if_neg (ne' (by omega) (by omega) (by omega)), if_neg (ne' (by omega) (by omega) (by omega)), h1.mem]
    have o2 : MemEqOutside [(aHL, aHL + 8 * nx), (aHN, aHN + 8 * F.length)] s t := fun a ha => by
      rw [m2, if_neg, if_neg, h1.mem]
      · rintro rfl; have := ha (aHN, aHN + 8 * F.length) (by simp); rw [tn (by omega)] at this; dsimp only at this; omega
      · rintro rfl; have := ha (aHL, aHL + 8 * nx) (by simp); rw [tn (by omega)] at this; dsimp only at this; omega
    obtain ⟨u, run3, pc3, rg3, hu, o3⟩ := ih t (by omega) pc2
      (by rw [t5, h1.regs .x5 (by decide), r5]; exact sub8 _ (by decide))
      (by rw [t6, h1.regs .x6 (by decide), r6, show eb + 24 * (m + 1) = eb + 24 * m + 24 by ring]; exact sub8 _ (by decide))
      (by rw [t30, a30])
      (by rw [rg2 .x31 (by decide), h1.regs .x31 (by decide), r31])
      (fun j hj => by
        have : Sr.lw t eb j = Sr.lw s eb j := by
          unfold Sr.lw; rw [o2 _ fun r hr => by rw [tn (by omega)]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> dsimp only <;> omega]
        rw [this]; exact hL j hj)
      (fun x h => by
        rw [wl_step (by omega) x]
        split_ifs with e
        · have e : x = x0 := e.symm
          subst e
          refine ⟨by rw [m2, if_pos rfl, tn (by omega)], ?_⟩
          rw [m2, if_neg (ne' (by omega) (by omega) (by omega)), if_pos rfl, h1.mem]
          exact (hI _ h).congr fun j hj => nHN j (mem_wl hj).2 (by have := (mem_wl hj).1; omega)
        · rw [m2, if_neg (ne' (by omega) (by omega) (fun h' => e (by omega))), if_neg (ne' (by omega) (by omega) (by omega)), h1.mem]
          refine (hI x h).congr fun j hj => ?_
          have := mem_wl hj
          have hjm : j ≠ m := by have := (mem_wl hj).1; omega
          exact nHN j this.2 hjm)
    refine ⟨u, ?_, pc3, ?_, hu, fun a ha => (o3 a ha).trans (o2 a ha)⟩
    · rw [show 11 * (m + 1) + 1 = 1 + 10 + (11 * m + 1) by ring]; exact (h1.run.trans run2).trans run3
    · intro r hr
      rw [rg3 r hr, rg2 r hr, h1.regs r (by simp)]

-- (JU3)

/-! # Join, use phase: addresses from the row of node `i` -/

theorem ju_rowk (nds : List (List Node)) {i e : Nat} (h1 : 1 ≤ i) (he : e < 2) :
    (s54T nds).row (2 * i + e) = (s54T nds).row i + 64 := by
  show 0xfffd30 + 64 * (2 * i + e).log2 = 0xfffd30 + 64 * i.log2 + 64
  rw [log2_kid54 h1 he]; ring

theorem ju_rowv (nds : List (List Node)) (i : Nat) : (s54T nds).row i = 0xfffd30 + 64 * i.log2 := rfl

theorem ju_lg (i : Nat) (h1 : 1 ≤ i) (hi : i < 412) : i.log2 < 9 := by
  have := (Nat.log2_lt (by omega)).mpr (show i < 2 ^ 9 by omega); omega

/-- `ms_ub_head` for child `2 i + e`. -/
theorem ju_ub {nds : List (List Node)} {s : MachineState} (hE : SEnv nds s) {i e : Nat} (h1 : 2 ≤ i) (hi : i < 412) (he : e < 2)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 ((s54T nds).row i)) (hx28 : s.getReg .x28 = BitVec.ofNat 64 (2 * i + e)) :
    s.getReg .x28 <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64) + s.getMem (s.getReg .x9 + 120#64) =
      BitVec.ofNat 64 ((s54T nds).ub (2 * i + e)) ∧ OK (s.getReg .x9 + 104#64) ∧ OK (s.getReg .x9 + 120#64) := by
  have nd : (s54T nds).Nd (2 * i + e) := ⟨by omega, by change _ < 2 * 412; omega⟩
  have rk := ju_rowk nds (i := i) (by omega) he
  have lg := ju_lg i (by omega) hi
  have rv := ju_rowv nds i
  have e104 : s.getReg .x9 + 104#64 = BitVec.ofNat 64 ((s54T nds).row (2 * i + e) + 8 * 5) := by
    rw [hx9, show (104#64 : Word) = BitVec.ofNat 64 104 from rfl, ad8, rk]
  have e120 : s.getReg .x9 + 120#64 = BitVec.ofNat 64 ((s54T nds).row (2 * i + e) + 8 * 7) := by
    rw [hx9, show (120#64 : Word) = BitVec.ofNat 64 120 from rfl, ad8, rk]
  refine ⟨?_, by rw [e104]; exact row_ok (by omega) (by omega) (by omega), by rw [e120]; exact row_ok (by omega) (by omega) (by omega)⟩
  rw [e104, e120, rowW54 hE (by omega) (by omega) (by omega), rowW54 hE (by omega) (by omega) (by omega), hx28,
    ← (s54_ub_ok nds nd).1, w_ne6 nds (by omega)]
  have sh := (s54_nodeRow (i := 2 * i + e) ⟨by omega, by omega⟩).1.sh_hi
  unfold s54Sh s54N
  unfold s54N at sh
  rw [Nat.mod_eq_of_lt sh]


/-- Registers the use phase may change. -/
abbrev UL : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x25, .x26, .x27, .x28, .x29, .x30, .x31]

theorem ju_ru {cl : List Reg} {s t : MachineState} (h : RegsPreserved cl s t) (hc : ∀ r ∈ cl, r ∈ UL := by decide) :
    RegsPreserved UL s t := h.mono hc

theorem ju_rt {s t u : MachineState} (h : RegsPreserved UL s t) (h' : RegsPreserved UL t u) : RegsPreserved UL s u :=
  h.trans h' (fun _ h => h) (fun _ h => h)

/-- The clearing loop, also for `nx = 0`. -/
theorem ju_zero (s : MachineState) {nx : Nat} (hnx : nx ≤ 6144) (hpc : s.pc = ad MB 138)
    (h6 : s.getReg .x6 = BitVec.ofNat 64 aHL) (h5 : s.getReg .x5 = BitVec.ofNat 64 (aHL + 8 * nx)) :
    ∃ t, SafeSteps s54KgImage s (3 * max nx 1) (3 * max nx 1) t ∧ t.pc = ad MB 141 ∧ RegsPreserved [.x6] s t ∧
      (∀ j, j < nx → t.getMem (BitVec.ofNat 64 (aHL + 8 * j)) = 0#64) ∧ MemEqOutside [(aHL, aHL + 8 * max nx 1)] s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have q1 : aHL = 0x118000 := rfl
  rcases Nat.eq_zero_or_pos nx with rfl | hp
  · obtain ⟨t, run, pc, regs, -, mem⟩ := ju_bZ s hpc (by rw [h6]; exact ok_lo (by omega) (by simp only [VM_LO]; omega))
    rw [h6, ad8, h5, tn (by omega), tn (by omega), if_neg (by omega)] at pc
    refine ⟨t, run, pc, regs, fun j hj => absurd hj (by omega), fun a ha => ?_⟩
    rw [mem, h6, if_neg]
    rintro rfl
    have := ha _ List.mem_cons_self
    rw [tn (by omega)] at this; dsimp only at this; omega
  · obtain ⟨t, run, pc, regs, z, o⟩ := ju_zl (nx - 1) 0 s (n := nx) (by omega) hnx hpc (by rw [h6]) h5
    rw [show nx - 1 + 1 = max nx 1 by omega] at run
    exact ⟨t, run, pc, regs, fun j hj => z j (by omega) hj, by rw [show max nx 1 = nx by omega]; simpa using o⟩

set_option maxHeartbeats 4000000 in
/-- **The head of the use phase** (ms 131–163): the full count, the table by left index, the first left entry. -/
theorem ju_pre {nds : List (List Node)} {s : MachineState} {i rd nx u0 u1 : Nat} {F : List PEnt}
    (hpc : s.pc = ad MB 131) (hE : SEnv nds s) (h1 : 2 ≤ i) (hi : i < 412)
    (hA : AtS (s54T nds) s i F.length) (hN : S54NodeL (s54T nds) s i rd F)
    (hcnt : s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i))) = BitVec.ofNat 64 nx) (hnx : nx ≤ 6144) (hli : ∀ e ∈ F, e.li < nx)
    (hF : F.length ≤ 11264)
    (hub : s.getMem (BitVec.ofNat 64 ((s54T nds).ub (2 * i))) = BitVec.ofNat 64 (u0 + 2 ^ 32 * u1)) (hu0 : u0 < 2 ^ 32)
    (hu1 : u1 < 2 ^ 32) :
    ∃ t n c, n ≤ 3 * nx + 11 * F.length + 40 ∧ SafeSteps s54KgImage s n c t ∧ t.pc = ad MB 164 ∧ SEnv nds t ∧
      AtS (s54T nds) t i F.length ∧ t.getReg .x26 = 0#64 ∧ t.getReg .x27 = BitVec.ofNat 64 u0 ∧ HlI t F nx 0 ∧
      t.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 F.length ∧ RegsPreserved UL s t ∧
      (∀ a, a < MEMORY_BYTES → ¬ (Tab.sa i + 8 ≤ a ∧ a < Tab.sa i + 16) → ¬ (aHL ≤ a ∧ a < aHL + 8 * 6144) →
        ¬ (aHN ≤ a ∧ a < aHN + 8 * F.length) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) ∧
      MemEqOutside (S54Wr (s54T nds)) s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hV : VM_LO = 0xf80000 := rfl
  have q1 : aHL = 0x118000 := rfl
  have q3 : aHN = 0x172000 := rfl
  have hs : ∀ j, Tab.sa j = 0x110000 + 32 * j := fun _ => rfl
  have nd : (s54T nds).Nd i := ⟨h1, by change i < 2 * 412; omega⟩
  have hsi := hs i
  have hs2 := hs (2 * i)
  have nl : (s54T nds).Nd (2 * i) := ⟨by omega, by change 2 * i < 2 * 412; omega⟩
  obtain ⟨eb1, eb8, eb0, ebB⟩ := s54_eb_ok nds nd
  obtain ⟨-, ub8, ub0, ubB⟩ := s54_ub_ok nds nl
  have rm := (s54_room_le nds nd).1
  have hTL : S54_TAB_LO = 0x5b8000 := rfl
  have hTH : S54_TAB_HI = 0xddf000 := rfl
  have hEH : S54_ENT_HI = 0x58c000 := rfl
  have hr := hN.room
  have rv := ju_rowv nds i
  have lg := ju_lg i (by omega) hi
  -- ms 131
  obtain ⟨s1, run1, pc1, rg1, m1⟩ := ju_bA0 s hpc (by rw [hA.2.1, ad8]; exact ok_lo (by rw [hs]; omega) (by rw [hs]; omega))
  rw [hA.2.1, hA.2.2, ad8] at m1
  -- ms 132–137
  have e6 : s1.getReg .x22 + s1.getReg .x8 <<< ((6#64 : Word).toNat % 64) = BitVec.ofNat 64 (Tab.sa (2 * i)) := by
    rw [rg1 _ (by simp), rg1 _ (by simp), hE.s6, hA.1.1, show (6#64 : Word).toNat % 64 = 6 from rfl,
      show (0x110000#64 : Word) = BitVec.ofNat 64 0x110000 from rfl, shl_nat _ _ 6 (by decide), hs]; congr 1; omega
  obtain ⟨s2, h2, x5b, x6b⟩ := ju_bA s1 pc1 (by rw [e6]; exact ok_lo (by rw [hs]; omega) (by rw [hs]; omega))
  rw [e6, m1, if_neg (ne' (x := Tab.sa (2 * i)) (y := Tab.sa i + 8) (by rw [hs]; omega) (by rw [hs]; omega) (by rw [hs, hs]; omega)), hcnt,
    show (3#64 : Word).toNat % 64 = 3 from rfl, BitVec.add_comm, show (1146880#64 : Word) = BitVec.ofNat 64 aHL from rfl,
    shl_nat _ _ 3 (by decide)] at x5b
  -- ms 138–140
  obtain ⟨s3, run3, pc3, rg3, z3, o3⟩ := ju_zero s2 hnx h2.pc (by rw [x6b]) (by rw [x5b]; norm_num)
  -- ms 141
  have x9 : s3.getReg .x9 = BitVec.ofNat 64 ((s54T nds).row i) := by
    rw [rg3 _ (by simp), h2.regs _ (by simp), rg1 _ (by simp), hA.1.2]
  have x8 : s3.getReg .x8 = BitVec.ofNat 64 i := by
    rw [rg3 _ (by simp), h2.regs _ (by simp), rg1 _ (by simp), hA.1.1]
  obtain ⟨s4, run4, pc4, x13, rg4, m4⟩ := callBase (k := 141) (w := 0x3c0000ef#32) (off := 0x3c0#21) (by decide) (by decide) rfl
    (by decide) s3 pc3 (by rw [x9, rv]; exact ok_hi (by omega) (by simp only [VM_HI]; omega) (by omega))
    (by rw [x9, ad8, rv]; exact ok_hi (by omega) (by simp only [VM_HI]; omega) (by omega))
  have fr3 : ∀ a, a < MEMORY_BYTES → ¬ (Tab.sa i + 8 ≤ a ∧ a < Tab.sa i + 16) → ¬ (aHL ≤ a ∧ a < aHL + 8 * 6144) →
      s3.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha n1 n2 => by
    rw [o3 _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega), h2.mem, m1,
      if_neg (ne' (by omega) (by rw [hs]; omega) (fun h => n1 (by rw [h]; omega)))]
  have E3 : SEnv nds s3 := SEnv.frameT hE (fun r hr => by
      rw [rg3 _ (by revert r; decide), h2.regs _ (by revert r; decide), rg1 _ (by simp)])
    (fun a ha h0 h1 => fr3 a ha (by rw [hs]; omega) (by omega))
  rw [x9, x8, ebT E3.tab nd] at x13
  -- ms 142–148
  obtain ⟨s5, c5, run5, pc5, rg5, m5, x5c, x6c, x30c, x31c⟩ := ju_bC s4 pc4
  have x25 : s4.getReg .x25 = BitVec.ofNat 64 F.length := by
    rw [rg4 _ (by simp), rg3 _ (by simp), h2.regs _ (by simp), rg1 _ (by simp), hA.2.2]
  rw [x25] at x5c x30c
  rw [x13, x25, rg4 _ (by simp), rg3 _ (by simp), h2.regs _ (by simp), rg1 _ (by simp), hE.s2, mul24] at x6c
  rw [show (3#64 : Word).toNat % 64 = 3 from rfl, BitVec.add_comm, show (1515520#64 : Word) = BitVec.ofNat 64 aHN from rfl,
    shl_nat _ _ 3 (by decide)] at x30c
  -- ms 149–159
  have fr5 : ∀ a, a < MEMORY_BYTES → ¬ (Tab.sa i + 8 ≤ a ∧ a < Tab.sa i + 16) → ¬ (aHL ≤ a ∧ a < aHL + 8 * 6144) →
      s5.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha n1 n2 => by
    rw [m5, m4]; exact fr3 a ha n1 n2
  obtain ⟨s6, run6, pc6, rg6, hl6, o6⟩ := ju_hl (F := F) (nx := nx) eb8 eb0 (by omega) hnx hF hli F.length s5 le_rfl pc5 x5c
    x6c (by rw [x30c]; norm_num) (by rw [x31c])
    (fun j hj => by
      have : Sr.lw s5 ((s54T nds).eb i) j = Sr.lw s ((s54T nds).eb i) j := by
        unfold Sr.lw; rw [fr5 _ (by omega) (by rw [hs]; omega) (by omega)]
      rw [this]; exact hN.ents.lws j hj)
    (fun x hx => by
      rw [wl_end, m5, m4, z3 x hx]; rfl)
  -- ms 160–161
  obtain ⟨s7, h7, x26d, x28d⟩ := ju_bD s6 pc6
  have k6 : ∀ r, r ∉ UL → s6.getReg r = s.getReg r := fun r hr =>
    (ju_rt (ju_rt (ju_rt (ju_rt (ju_rt (ju_ru rg1) (ju_ru h2.regs)) (ju_ru rg3)) (ju_ru rg4)) (ju_ru rg5)) (ju_ru rg6)) r hr
  have x8' : s6.getReg .x8 = BitVec.ofNat 64 i := (k6 _ (by decide)).trans hA.1.1
  have x9' : s6.getReg .x9 = BitVec.ofNat 64 ((s54T nds).row i) := (k6 _ (by decide)).trans hA.1.2
  rw [x8', show (1#64 : Word).toNat % 64 = 1 from rfl, lz_shl1 i (by omega)] at x28d
  -- ms 162
  have fr6 : ∀ a, a < MEMORY_BYTES → ¬ (Tab.sa i + 8 ≤ a ∧ a < Tab.sa i + 16) → ¬ (aHL ≤ a ∧ a < aHL + 8 * 6144) →
      ¬ (aHN ≤ a ∧ a < aHN + 8 * F.length) → s7.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
    intro a ha n1 n2 n3
    rw [h7.mem, o6 _ ?_]
    · exact fr5 a ha n1 n2
    · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> rw [tn (by omega)] <;> dsimp only <;> omega
  obtain ⟨ub, ok1, ok2⟩ := ju_ub (e := 0) (s := s7) (nds := nds)
    (SEnv.frameT hE (fun r hr => by rw [h7.regs _ (by revert r; decide)]; exact k6 r (by revert r; decide))
      (fun a ha h0 h1 => fr6 a ha (by rw [hs]; omega) (by omega) (by omega)))
    h1 hi (by omega) (by rw [h7.regs _ (by decide), x9']) (by rw [x28d, Nat.add_zero])
  obtain ⟨s8, run8, pc8, x5e, rg8, m8⟩ := callHead (k := 162) (w := 0x358000ef#32) (off := 0x358#21) (by decide) (by decide) rfl
    (by decide) s7 h7.pc ok1 ok2
  rw [Nat.add_zero] at ub
  rw [ub] at x5e
  -- ms 163
  obtain ⟨t, h9, x27e⟩ := ju_bE1 s8 pc8 (by rw [x5e, tn (by omega)]; exact ub8)
    (by rw [x5e]; exact ok_sub_lo (by omega) (by omega))
  have frT : ∀ a, a < MEMORY_BYTES → ¬ (Tab.sa i + 8 ≤ a ∧ a < Tab.sa i + 16) → ¬ (aHL ≤ a ∧ a < aHL + 8 * 6144) →
      ¬ (aHN ≤ a ∧ a < aHN + 8 * F.length) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha n1 n2 n3 => by
    rw [h9.mem, m8]; exact fr6 a ha n1 n2 n3
  have kT : RegsPreserved UL s t :=
    ju_rt (ju_rt (ju_rt (fun r hr => k6 r hr) (ju_ru h7.regs)) (ju_ru rg8)) (ju_ru h9.regs)
  rw [x5e, m8, fr6 _ (by omega) (by rw [hs]; omega) (by omega) (by omega), hub, wu_lo hu0 hu1] at x27e
  · refine ⟨t, 1 + 6 + 3 * max nx 1 + 6 + 7 + (11 * F.length + 1) + 2 + 6 + 1, _, by omega,
      ((((((((run1.trans h2.run).trans run3).trans run4).trans run5).trans run6).trans h7.run).trans run8).trans h9.run),
      h9.pc, ?_, ⟨⟨(kT _ (by decide)).trans hA.1.1, (kT _ (by decide)).trans hA.1.2⟩, (kT _ (by decide)).trans hA.2.1, ?_⟩,
      ?_, x27e, ?_, ?_, kT, frT, ?_⟩
    · exact SEnv.frameT hE (fun r hr => kT r (by revert r; decide)) (fun a ha h0 h1 => frT a ha (by rw [hs]; omega) (by omega) (by omega))
    · rw [h9.regs _ (by decide), rg8 _ (by decide), h7.regs _ (by decide), rg6 _ (by decide), rg5 _ (by decide)]; exact x25
    · rw [h9.regs _ (by decide), rg8 _ (by decide)]; exact x26d
    · intro x hx
      rw [h9.mem, m8, h7.mem]; exact (hl6 x hx).congr fun j _ => by rw [h9.mem, m8, h7.mem]
    · rw [h9.mem, m8, h7.mem, o6 _ ?_, m5, m4, o3 _ ?_, h2.mem, m1, if_pos rfl]
      · intro r hr; rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; rw [hs]; omega
      · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> rw [tn (by omega)] <;> dsimp only <;> rw [hs] <;> omega
    · intro a ha
      have a2 := ha (0x110000, S54_TAB_HI) (by simp)
      dsimp only at a2
      rw [show S54_TAB_HI = 0xddf000 from rfl] at a2
      have mx : max nx 1 ≤ 6144 := by omega
      have g1 : ∀ rng ∈ [(aHL, aHL + 8 * nx), (aHN, aHN + 8 * F.length)], a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
        intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> dsimp only <;> omega
      have g2 : ∀ rng ∈ [(aHL, aHL + 8 * max nx 1)], a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
        intro r hr; rw [List.mem_singleton.mp hr]; dsimp only; omega
      have g3 : ¬ a = BitVec.ofNat 64 (Tab.sa i + 8) := by
        rintro rfl; rw [tn (by rw [hs]; omega), hs] at a2; omega
      rw [h9.mem, m8, h7.mem, o6 _ g1, m5, m4, o3 _ g2, h2.mem, m1, if_neg g3]



-- (JU4)

/-! # Join, use phase: the helper calls -/

/-- `jal ms_fix_cap` at word `k`. -/
theorem ju_cap {nds : List (List Node)} {k : Nat} (hk : k < 279) {w : BitVec 32} {off : BitVec 21}
    (hw : (CODE_ms_search.drop k).take 1 = [w]) (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (ht : ad MB k + signExtend21 off = S54_PC_ms_fix_cap) {s : MachineState} (hpc : s.pc = ad MB k) (hE : SEnv nds s)
    {i : Nat} (h1 : 1 ≤ i) (hi : i < 412) (hA : AtN (s54T nds) s i) :
    ∃ t n, n ≤ 5 ∧ SafeSteps s54KgImage s n n t ∧ t.pc = ad MB (k + 1) ∧ t.getReg .x5 = BitVec.ofNat 64 ((s54T nds).cap i) ∧
      RegsPreserved [.x1, .x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hVH : VM_HI = 0xfc0000 := rfl
  obtain ⟨s1, run1, pc1, ra1, rg1, m1⟩ := bcall hk hw hd ht s hpc
  have rowv : (s54T nds).row i = 0xfffd30 + 64 * i.log2 := rfl
  have lgi := ju_lg i h1 hi
  have x9 : s1.getReg .x9 = BitVec.ofNat 64 ((s54T nds).row i) := (rg1 _ (by decide)).trans hA.2
  obtain ⟨s2, k2, hk2, run2, pc2, x5, rg2, m2⟩ := s54_ms_fix_cap_safe s1 pc1 i (by omega) ((rg1 _ (by decide)).trans hA.1)
    ((rg1 _ (by decide)).trans hE.s7) (fun _ => by rw [x9, ad8, rowv]; exact ok_hi (by omega) (by omega) (by omega))
  rw [ra1] at pc2
  have w2 : s1.getMem (s1.getReg .x9 + 16#64) = s54W i.log2 2 := by
    rw [x9, show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl, ad8, m1, rowW54 hE (by omega) (by omega) (by omega)]
  rw [w2] at x5
  have cv := jm_capv nds h1 hi
  refine ⟨s2, 1 + k2, by omega, run1.trans run2, pc2, ?_, rg1.trans rg2 (by decide) (by decide), fun a => (m2 a).trans (m1 a)⟩
  rw [x5]; apply BitVec.eq_of_toNat_eq; rw [cv, tnat (by have := BitVec.isLt (if i < 206 then s54W i.log2 2 else 13#64); omega)]

/-- `jal ms_kids` at word `k`: the addresses of left entry `a` and right entry `b`. -/
theorem ju_kids {nds : List (List Node)} {k : Nat} (hk : k < 279) {w : BitVec 32} {off : BitVec 21}
    (hw : (CODE_ms_search.drop k).take 1 = [w]) (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (ht : ad MB k + signExtend21 off = S54_PC_ms_kids) {s : MachineState} (hpc : s.pc = ad MB k) (hE : SEnv nds s)
    {i a b : Nat} (h1 : 2 ≤ i) (hi : i < 412) (hA : AtN (s54T nds) s i) (r10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (r11 : s.getReg .x11 = BitVec.ofNat 64 b) :
    ∃ t, SafeSteps s54KgImage s 12 21 t ∧ t.pc = ad MB (k + 1) ∧
      t.getReg .x10 = BitVec.ofNat 64 ((s54T nds).eb (2 * i) + 24 * a) ∧
      t.getReg .x11 = BitVec.ofNat 64 ((s54T nds).eb (2 * i + 1) + 24 * b) ∧
      RegsPreserved [.x1, .x6, .x10, .x11, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hVH : VM_HI = 0xfc0000 := rfl
  obtain ⟨s1, run1, pc1, ra1, rg1, m1⟩ := bcall hk hw hd ht s hpc
  have nl : (s54T nds).Nd (2 * i) := ⟨by omega, by change 2 * i < 2 * 412; omega⟩
  have nr : (s54T nds).Nd (2 * i + 1) := ⟨by omega, by change 2 * i + 1 < 2 * 412; omega⟩
  obtain ⟨ebl1, -, -, -⟩ := s54_eb_ok nds nl
  obtain ⟨ebr1, -, -, -⟩ := s54_eb_ok nds nr
  have lg := log2_kid54 (i := i) (e := 0) (by omega) (by omega)
  have lg' := log2_kid54 (i := i) (e := 1) (by omega) (by omega)
  rw [Nat.add_zero] at lg
  have lgi := ju_lg i (by omega) hi
  rw [lg, w_ne6 nds (by omega), w_ne6 nds (by omega)] at ebl1
  rw [lg', w_ne6 nds (by omega), w_ne6 nds (by omega)] at ebr1
  have rowv : (s54T nds).row i = 0xfffd30 + 64 * i.log2 := rfl
  have rowk : (s54T nds).row (2 * i) = (s54T nds).row i + 64 := by
    have := ju_rowk nds (i := i) (e := 0) (by omega) (by omega); simpa using this
  have x9 : s1.getReg .x9 = BitVec.ofNat 64 ((s54T nds).row i) := (rg1 _ (by decide)).trans hA.2
  have x8 : s1.getReg .x8 = BitVec.ofNat 64 i := (rg1 _ (by decide)).trans hA.1
  have Wk : ∀ j, j < 8 → s1.getMem (s1.getReg .x9 + BitVec.ofNat 64 (64 + 8 * j)) = s54W (i.log2 + 1) j := fun j hj => by
    rw [x9, ad8, m1, ← Nat.add_assoc, ← rowk, rowW54 hE (by omega) (by omega) hj, lg]
  have W0 := Wk 0 (by omega)
  have W1 := Wk 1 (by omega)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at W0 W1
  have okh : ∀ j, j < 10 → safeAccessValid (s1.getReg .x9 + BitVec.ofNat 64 (8 * j)) 8 = true := fun j hj => by
    rw [x9, ad8, rowv]; exact ok_hi (by omega) (by omega) (by omega)
  obtain ⟨s2, run2, pc2, x10, x11, rg2, m2⟩ := s54_ms_kids_safe s1 pc1 ((rg1 _ (by decide)).trans hE.s2) (okh 8 (by omega))
    (okh 9 (by omega))
  rw [ra1] at pc2
  refine ⟨s2, run1.trans run2, pc2, ?_, ?_, rg1.trans rg2 (by decide) (by decide), fun a => (m2 a).trans (m1 a)⟩
  · rw [x10, x8, rg1 .x10 (by decide), r10, lz_shl1 i (by omega), show (72#64 : Word) = BitVec.ofNat 64 (64 + 8 * 1) from rfl,
      show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, W1, W0, BitVec.mul_comm, ebl1, ← ad8, BitVec.mul_comm,
      ← BitVec.ofNat_mul]
  · rw [x11, x8, rg1 .x11 (by decide), r11, lz_shl1 i (by omega), show (72#64 : Word) = BitVec.ofNat 64 (64 + 8 * 1) from rfl,
      show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, W1, W0, ← ad8, ← ebr1, ← ad8 (2 * i) 1, BitVec.mul_add, BitVec.mul_one,
      show BitVec.ofNat 64 (24 * b) = BitVec.ofNat 64 b * 24#64 by rw [Nat.mul_comm, BitVec.ofNat_mul]]
    ac_rfl


theorem ju_mod64 : ∀ d < 10, 2 ^ 64 % mMod 3 d = if mMod 3 d = 36 then 16 else 0 := by decide

/-- ms 169–174: the residue of the left entry at `ptr` (in `x10`) for the buckets of `2 i + 1`. -/
theorem ju_resB {nds : List (List Node)} {s : MachineState} (hpc : s.pc = ad MB 169) (hE : SEnv nds s) {i : Nat}
    (h1 : 2 ≤ i) (hi : i < 412) (hA : AtN (s54T nds) s i) {ptr : Nat} {v : Node} (r10 : s.getReg .x10 = BitVec.ofNat 64 ptr)
    (hp8 : ptr % 8 = 0) (hpH : ptr + 16 ≤ VM_LO) (hV : Val s ptr v) :
    ∃ t n c, n ≤ 22 ∧ SafeSteps s54KgImage s n c t ∧ t.pc = ad MB 175 ∧
      t.getReg .x30 = BitVec.ofNat 64 (8 * (v.toNat % (s54T nds).bt (2 * i + 1))) ∧
      RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hVH : VM_HI = 0xfc0000 := rfl
  have nr : (s54T nds).Nd (2 * i + 1) := ⟨by omega, by change 2 * i + 1 < 2 * 412; omega⟩
  obtain ⟨m1, -, -, m20, mw⟩ := s54_mod_ok nds nr
  have bt : (s54T nds).bt (2 * i + 1) = s54Mod (2 * i + 1) := rfl
  rw [bt]
  set m := s54Mod (2 * i + 1) with hm
  have lg' := log2_kid54 (i := i) (e := 1) (by omega) (by omega)
  have lgi := ju_lg i (by omega) hi
  have rowv : (s54T nds).row i = 0xfffd30 + 64 * i.log2 := rfl
  -- ms 169–172
  have x8 := hA.1
  have x9 := hA.2
  have hk : (if m = 36 then 16 else 0) < m := by split_ifs with h <;> omega
  have mm : 2 * i < 206 → m = mMod 3 (2 * i + 1).log2 := fun h => by rw [hm]; unfold s54Mod; rw [if_pos (by omega)]
  have S2 : ∃ s2 n, n ≤ 4 ∧ SafeSteps s54KgImage s n n s2 ∧ s2.pc = ad MB 173 ∧ RegsPreserved [.x5, .x31] s s2 ∧
      (∀ a, s2.getMem a = s.getMem a) ∧
      ((s2.getReg .x31 = 0#64 ∧ m = 1) ∨
       (s2.getReg .x31 = BitVec.ofNat 64 (m + (if m = 36 then 16 else 0) * 2 ^ 32) ∧ (if m = 36 then 16 else 0) = 2 ^ 64 % m)) := by
    obtain ⟨s1, h1b, x31a⟩ := ju_bH s hpc
    rw [x8, show (1#64 : Word).toNat % 64 = 1 from rfl, lz_shl1 i (by omega), hE.s7, tnat (by omega),
      show (206#64 : Word).toNat = 206 from rfl] at h1b
    by_cases c : 2 * i < 206
    · have pc1 := h1b.pc
      rw [if_neg (by omega)] at pc1
      have e88 : s1.getReg .x9 + 88#64 = BitVec.ofNat 64 ((s54T nds).row (2 * i + 1) + 8 * 3) := by
        rw [h1b.regs _ (by decide), x9, show (88#64 : Word) = BitVec.ofNat 64 88 from rfl, ad8, ju_rowk nds (by omega) (by omega)]
      obtain ⟨s2, h2b, x31b⟩ := ju_bH2 s1 pc1 (by rw [e88]; exact row_ok (by omega) (by omega) (by omega))
      rw [e88, h1b.mem, rowW54 hE (by omega) (by omega) (by omega), ← w_ne6 nds (by omega), mw (by omega)] at x31b
      refine ⟨s2, 4, le_rfl, h1b.run.trans h2b.run, h2b.pc, h1b.regs.trans h2b.regs (by decide) (by decide),
        fun a => (h2b.mem a).trans (h1b.mem a), .inr ⟨?_, ?_⟩⟩
      · rw [x31b]; congr 1; split_ifs <;> ring
      · rw [mm c, ju_mod64 _ (by have := Nat.log2_lt (n := 2 * i + 1) (by omega) |>.mpr (show 2 * i + 1 < 2 ^ 10 by omega); omega),
          ← mm c]
    · have pc1 := h1b.pc
      rw [if_pos (by omega)] at pc1
      refine ⟨s1, 3, by omega, h1b.run, pc1, h1b.regs, h1b.mem, .inl ⟨x31a, ?_⟩⟩
      rw [hm]; unfold s54Mod; rw [if_neg (by omega)]
  obtain ⟨s2, n2, hn2, run2, pc2, rg2, m2, cx⟩ := S2
  -- ms 173
  obtain ⟨s3, h3, x5c⟩ := ju_bI s2 pc2
  -- ms 174
  obtain ⟨s4, run4, pc4, -, ra4, rg4, m4⟩ := s54_call_t2_safe (p := ad MB 174) (w := 0x2f0003ef#32) (off := 0x2f0#21)
    (tgt := S54_PC_ms_res) (CodeAt.sub codeAt_ms_search 174 1 (by decide)) rfl (by decide) s3 h3.pc
  have M4 : ∀ a, s4.getMem a = s.getMem a := fun a => by rw [m4, h3.mem, m2]
  obtain ⟨s5, n5, c5, hn5, -, run5, pc5, x30, rg5, m5⟩ := s54_ms_res_safe s4 pc4 ptr m (if m = 36 then 16 else 0) v m1 m20 hk hp8 hpH
    (by rw [rg4 _ (by decide), x5c, rg2 _ (by decide), r10])
    (by rw [rg4 _ (by decide), h3.regs _ (by decide)]; rcases cx with ⟨c1, -⟩ | ⟨c1, -⟩
        · exact .inl c1
        · exact .inr c1)
    (by rw [rg4 _ (by decide), h3.regs _ (by decide)]; rcases cx with ⟨-, c2⟩ | ⟨c1, -⟩
        · exact fun _ => c2
        · intro h; rw [c1] at h
          have := congrArg BitVec.toNat h
          rw [tnat (by split_ifs <;> omega)] at this; simp at this; omega)
    (by rw [rg4 _ (by decide), h3.regs _ (by decide)]; rcases cx with ⟨c1, -⟩ | ⟨-, c2⟩
        · exact fun h => absurd c1 h
        · exact fun _ => c2)
    (by rw [M4]; exact hV.1) (by rw [M4]; exact hV.2.1) hV.2.2
  rw [ra4] at pc5
  refine ⟨s5, n2 + 1 + 1 + n5, _, by omega, ((run2.trans h3.run).trans run4).trans run5, ?_, x30, ?_, fun a => (m5 a).trans (M4 a)⟩
  · rw [pc5]; unfold ad; rw [BitVec.add_assoc, ad8]
  · have L := [Reg.x5, .x6, .x7, .x28, .x29, .x30, .x31]
    exact (((rg2.trans (c := [.x5, .x6, .x7, .x28, .x29, .x30, .x31]) h3.regs (by decide) (by decide)).trans
      (c := [.x5, .x6, .x7, .x28, .x29, .x30, .x31]) rg4 (fun _ h => h) (by decide)).trans
      (c := [.x5, .x6, .x7, .x28, .x29, .x30, .x31]) rg5 (fun _ h => h) (by decide))

-- (JU5)

/-! # Join, use phase: marking the right partners of a left entry -/

theorem ju_lk {s : MachineState} {eb : Nat} : ∀ {l : List Nat} {h : Nat}, (∀ j ∈ l, j < 11264) → Lk s h l → h = hd1 l ∧ MarkChain s eb l
  | [], h, _, hl => ⟨hl, trivial⟩
  | j :: l, h, hb, ⟨e, hl⟩ => by
    obtain ⟨e', c⟩ := ju_lk (fun k hk => hb k (List.mem_cons_of_mem _ hk)) hl
    refine ⟨e, ?_, c⟩
    apply BitVec.eq_of_toNat_eq
    rw [tnat (by rw [← e']; exact BitVec.isLt _)]; exact e'

theorem ju_mc {s t : MachineState} {eb : Nat} (hm : ∀ a, t.getMem a = s.getMem a) : ∀ {l : List Nat}, MarkChain s eb l → MarkChain t eb l
  | [], _ => trivial
  | _ :: _, ⟨e, c⟩ => ⟨(hm _).trans e, ju_mc hm c⟩

theorem ju_and (n a : Nat) (ha : a = 0 ∨ a = 1) :
    BitVec.ofNat 64 n &&& (0#64 - BitVec.ofNat 64 a) = if a = 1 then BitVec.ofNat 64 n else 0#64 := by
  rcases ha with rfl | rfl
  · simp
  · rw [if_pos rfl, show (0#64 - BitVec.ofNat 64 1 : Word) = BitVec.allOnes 64 by decide, BitVec.and_allOnes]

/-- `jal ms_mark` at word `k` for left entry `x`: sets (`a4 = 1`) or clears (`a4 = 0`) the marks of its pairs. -/
theorem ju_mark {nds : List (List Node)} {k : Nat} (hk : k < 279) {w : BitVec 32} {off : BitVec 21}
    (hw : (CODE_ms_search.drop k).take 1 = [w]) (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (ht : ad MB k + signExtend21 off = S54_PC_ms_mark) {s : MachineState} (hpc : s.pc = ad MB k) (hE : SEnv nds s)
    {i x nx a4 : Nat} {F : List PEnt} {g : Nat → Nat} (h1 : 2 ≤ i) (hi : i < 412) (hA : AtN (s54T nds) s i)
    (r27 : s.getReg .x27 = BitVec.ofNat 64 (x + 1)) (r14 : s.getReg .x14 = BitVec.ofNat 64 a4) (ha4 : a4 = 0 ∨ a4 = 1)
    (hx : x < nx) (hnx : nx ≤ 6144) (hH : HlI s F nx 0) (hL : Lws s ((s54T nds).eb i) F) (hF : F.length ≤ 11264)
    (hR : F.length ≤ (s54T nds).room i) (hn : (F.map ixs).Nodup) (hri : ∀ e ∈ F, e.ri < 6144)
    (hW : Wds s aMK 6144 g) (hg : ∀ y < 6144, mark F x y = 0 → g y = 0) :
    ∃ t n c, n ≤ 14 * (withL F x).length + 17 ∧ SafeSteps s54KgImage s n c t ∧ t.pc = ad MB (k + 1) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x13, .x14, .x28, .x29, .x31] s t ∧
      MemEqOutside [(0xfffca0 + 120, 0xfffca0 + 128), (0x124000, 0x130000)] s t ∧
      Wds t aMK 6144 (fun y => if a4 = 1 then mark F x y else 0) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hV : VM_LO = 0xf80000 := rfl
  have hVH : VM_HI = 0xfc0000 := rfl
  have q1 : aMK = 0x124000 := rfl
  have nd : (s54T nds).Nd i := ⟨h1, by change i < 2 * 412; omega⟩
  obtain ⟨-, eb8, eb0, ebB⟩ := s54_eb_ok nds nd
  have rm := (s54_room_le nds nd).1
  have hEH : S54_ENT_HI = 0x58c000 := rfl
  have rowv : (s54T nds).row i = 0xfffd30 + 64 * i.log2 := rfl
  have lgi := ju_lg i (by omega) hi
  obtain ⟨s1, run1, pc1, ra1, rg1, m1⟩ := bcall hk hw hd ht s hpc
  have x9 : s1.getReg .x9 = BitVec.ofNat 64 ((s54T nds).row i) := (rg1 _ (by decide)).trans hA.2
  have x2 : s1.getReg .x2 = BitVec.ofNat 64 0xfffca0 := (rg1 _ (by decide)).trans hE.sp
  have a120 : s1.getReg .x2 + 120#64 = BitVec.ofNat 64 (0xfffca0 + 120) := by rw [x2]; rfl
  have hwl : ∀ j ∈ withL F x, j < F.length ∧ (F.getD j default).li = x := fun j hj => mem_withL.1 hj
  have rdv : ∀ j < F.length, (s1.getMem (BitVec.ofNat 64 ((s54T nds).eb i + 24 * j + 16))).toNat / 2 ^ 16 % 2 ^ 16 =
      (F.getD j default).ri := fun j hj => by
    rw [m1]; have := hL j hj; unfold Sr.lw at this; omega
  have hlk := ju_lk (eb := (s54T nds).eb i) (fun j hj => by have := (hwl j hj).1; omega) (by have := hH x hx; rwa [wl_zero] at this)
  obtain ⟨t, n, c, hn', -, run2, pc2, rg2, o2, hset, hkeep⟩ := s54_ms_mark_safe s1 pc1 ((s54T nds).eb i) F.length (x + 1)
    (withL F x) (BitVec.ofNat 64 a4) eb8 eb0 (by omega) (by omega) (by omega) (by omega)
    (by rw [a120]; exact ok_hi (by omega) (by omega) (by omega)) (by rw [a120, tn (by omega)]; omega)
    (by rw [x9, rowv]; exact ok_hi (by omega) (by omega) (by omega))
    (by rw [x9, ad8, rowv]; exact ok_hi (by omega) (by omega) (by omega))
    (by rw [x9, a120, rowv]; exact ne' (by omega) (by omega) (by omega))
    (by rw [x9, a120, ad8, rowv]; exact ne' (by omega) (by omega) (by omega))
    (by rw [x9, (rg1 _ (by decide)).trans hA.1, ebT (by intro k hk; rw [m1]; exact hE.tab k hk) nd])
    ((rg1 _ (by decide)).trans hE.s2) ((rg1 _ (by decide)).trans r27) ((rg1 _ (by decide)).trans r14)
    (by rw [m1, Nat.add_sub_cancel]; exact BitVec.eq_of_toNat_eq (by rw [tnat (by rw [← hlk.1]; exact BitVec.isLt _)]; exact hlk.1))
    (fun e he => (hwl e he).1) (List.Nodup.filter _ List.nodup_range)
    (fun e he => by rw [rdv e (hwl e he).1]; exact hri _ (by rw [List.getD_eq_getElem _ _ (hwl e he).1]; exact List.getElem_mem _))
    (ju_mc m1 hlk.2)
  have uq : ∀ e ∈ withL F x, ∀ e' ∈ withL F x, (F.getD e' default).ri = (F.getD e default).ri → e' = e := fun e he e' he' h => by
    obtain ⟨l1, l2⟩ := hwl e he
    obtain ⟨l1', l2'⟩ := hwl e' he'
    rw [List.getD_eq_getElem _ _ l1] at l2 h
    rw [List.getD_eq_getElem _ _ l1'] at l2' h
    have : (F.map ixs)[e']'(by simp; omega) = (F.map ixs)[e]'(by simp; omega) := by simp [ixs, l2, l2', h]
    exact (hn.getElem_inj_iff).1 this
  refine ⟨t, 1 + n, 1 + c, by omega, run1.trans run2, by rw [pc2, ra1], ?_, fun a ha => ?_, fun y hy => ?_⟩
  · exact rg1.trans rg2 (by decide) (by decide)
  · rw [o2 a ?_, m1]
    intro r hr; apply ha; rw [a120, tn (by omega)] at hr; exact hr
  · by_cases ex : ∃ e ∈ withL F x, (F.getD e default).ri = y
    · obtain ⟨e, he, hy'⟩ := ex
      have := hset e he (fun e' he' hne => by rw [rdv e' (hwl e' he').1, rdv e (hwl e he).1]; exact fun h => hne (uq e he e' he' h))
      rw [rdv e (hwl e he).1, hy', ju_and _ _ ha4] at this
      rw [this]
      have mk : mark F x y = e + 1 := by
        have := mark_of_mem hn (hwl e he).1; rwa [(hwl e he).2, hy'] at this
      split_ifs <;> simp [mk]
    · push Not at ex
      have mz := mark_zero ex
      rw [hkeep y hy (fun e he => by rw [rdv e (hwl e he).1]; exact ex e he), m1, hW y hy, hg y hy mz]
      dsimp only; rw [mz]; split_ifs <;> rfl

-- (JU6)

/-! # Join, use phase: invariants -/

/-- What the use phase reads from the children (in the state `sR` at ms 131) and knows of the full list `F`. -/
structure UK (nds : List (List Node)) (i : Nat) (l r : PSt) (F : List PEnt) (ur : List Nat) (sR : MachineState) : Prop where
  i2 : 2 ≤ i
  i4 : i < 412
  el : EntsAt sR ((s54T nds).eb (2 * i)) l.es
  er : EntsAt sR ((s54T nds).eb (2 * i + 1)) r.es
  rl : l.es.length ≤ (s54T nds).room (2 * i)
  rr : r.es.length ≤ (s54T nds).room (2 * i + 1)
  bk : S54Bkts 48 sR ((s54T nds).ub (2 * i + 1)) ((s54T nds).eb (2 * i + 1)) ((s54T nds).bt (2 * i + 1)) r.es ur
  urr : ∀ y ∈ ur, y < r.es.length
  urn : ur.Nodup
  fli : ∀ e ∈ F, e.li < l.es.length
  fri : ∀ e ∈ F, e.ri < r.es.length
  fnd : (F.map ixs).Nodup
  fc : F.length ≤ (s54T nds).cap i

/-- The state of the use phase between pairs. -/
structure UV (nds : List (List Node)) (i rd : Nat) (F : List PEnt) (nx : Nat) (sR t : MachineState) (es : List PEnt)
    (out : List Nat) : Prop where
  env : SEnv nds t
  at_ : AtS (s54T nds) t i es.length
  node : S54NodeL (s54T nds) t i rd es
  full : t.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 F.length
  arr : Arr t aES out
  s10 : t.getReg .x26 = BitVec.ofNat 64 out.length
  hl : HlI t F nx 0
  fr : ∀ a, a < MEMORY_BYTES → ¬ Scr (s54T nds) a → ¬ (0x118000 ≤ a ∧ a < 0x190000) → ¬ S54Own (s54T nds) i a →
    t.getMem (BitVec.ofNat 64 a) = sR.getMem (BitVec.ofNat 64 a)
  regs : RegsPreserved UL sR t
  nxb : nx ≤ 6144
  fb : F.length ≤ 11264
  ob : out.length ≤ 11264
  wr : MemEqOutside (S54Wr (s54T nds)) sR t

theorem wr_rng {nds : List (List Node)} {rs : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside rs s t)
    (hr : ∀ r ∈ rs, (0x1000 ≤ r.1 ∧ r.2 ≤ 0x1060) ∨ (0x110000 ≤ r.1 ∧ r.2 ≤ 0xddf000) ∨
      (0xfffca0 + 112 ≤ r.1 ∧ r.2 ≤ 0xfffca0 + 144)) :
    MemEqOutside (S54Wr (s54T nds)) s t := fun a ha => h a fun r hr' => by
  have a1 := ha (0x1000, 0x1060) (by simp [S54Wr])
  have a2 := ha (0x110000, S54_TAB_HI) (by simp [S54Wr])
  have a3 := ha ((s54T nds).F + 112, (s54T nds).F + 144) (by simp [S54Wr])
  have hF : (s54T nds).F = 0xfffca0 := rfl
  rw [hF] at a3
  rw [show S54_TAB_HI = 0xddf000 from rfl] at a2
  dsimp only at a1 a2 a3
  have := hr r hr'
  omega

theorem wr_if {nds : List (List Node)} {s t : MachineState} {v : Nat} {w : Word}
    (hv : (0x1000 ≤ v ∧ v + 8 ≤ 0x1060) ∨ (0x110000 ≤ v ∧ v + 8 ≤ 0xddf000) ∨ (0xfffca0 + 112 ≤ v ∧ v + 8 ≤ 0xfffca0 + 144))
    (h : ∀ a, t.getMem a = if a = BitVec.ofNat 64 v then w else s.getMem a) : MemEqOutside (S54Wr (s54T nds)) s t :=
  wr_rng (rs := [(v, v + 8)]) (fun a ha => by
      rw [h, if_neg]; rintro rfl; have := ha _ List.mem_cons_self
      rw [tn (by simp only [MEMORY_BYTES]; omega)] at this; dsimp only at this; omega)
    (fun r hr => by rw [List.mem_singleton.mp hr]; dsimp only; omega)

theorem ju_scrF (nds : List (List Node)) {a : Nat} (h : 0xfffca0 + 112 ≤ a ∧ a < 0xfffca0 + 144) : Scr (s54T nds) a := by
  unfold Scr; right; show S54_SP_F + 112 ≤ a ∧ a < S54_SP_F + 144; simp only [S54_SP_F, KG_SP69]; omega

/-- A step that writes only scratch and keeps the counters. -/
theorem UV.nop {nds : List (List Node)} {i rd nx : Nat} {F : List PEnt} {sR t t' : MachineState} {es : List PEnt}
    {out : List Nat} (h : UV nds i rd F nx sR t es out) (hi : 2 ≤ i) (hi' : i < 412) (hr : RegsPreserved UL t t')
    (h25 : t'.getReg .x25 = t.getReg .x25) (h26 : t'.getReg .x26 = t.getReg .x26)
    (hm : ∀ a, a < MEMORY_BYTES → ¬ Scr (s54T nds) a → t'.getMem (BitVec.ofNat 64 a) = t.getMem (BitVec.ofNat 64 a))
    (z1 : t'.getMem 0x1008#64 = 0#64) (z2 : t'.getMem 0x1030#64 = 0#64) (z3 : t'.getMem 0x1038#64 = 0#64)
    (hw : MemEqOutside (S54Wr (s54T nds)) t t') :
    UV nds i rd F nx sR t' es out := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have nd : (s54T nds).Nd i := ⟨hi, by change i < 2 * 412; omega⟩
  have hF : (s54T nds).F = 0xfffca0 := rfl
  have nS : ∀ a, a < 0x1000 ∨ (0x1060 ≤ a ∧ a < 0xfffca0 + 112) ∨ 0xfffca0 + 144 ≤ a → ¬ Scr (s54T nds) a := fun a ha hs => by
    unfold Scr at hs; rw [hF] at hs; omega
  have hs : ∀ j, Tab.sa j = 0x110000 + 32 * j := fun _ => rfl
  refine ⟨SEnv.frameN h.env (fun r hr' => hr r (by revert r hr'; decide)) (fun a ha h0 => hm a ha (nS a (by omega))) z1 z2 z3,
    ⟨⟨(hr _ (by decide)).trans h.at_.1.1, (hr _ (by decide)).trans h.at_.1.2⟩, (hr _ (by decide)).trans h.at_.2.1,
      h25.trans h.at_.2.2⟩,
    S54NodeL.frameZ nd (fun a ha => hm a (s54Own_scr nds (by omega) ha).2 (s54Own_scr nds (by omega) ha).1) h.node,
    (hm _ (by rw [hs]; omega) (nS _ (by rw [hs]; omega))).trans h.full,
    fun j hj => (hm _ (by have := h.ob; simp only [aES]; omega) (nS _ (by have := h.ob; simp only [aES]; omega))).trans (h.arr j hj),
    h26.trans h.s10,
    fun x hx => by
      have nx := h.nxb
      rw [hm _ (by simp only [aHL]; omega) (nS _ (by simp only [aHL]; omega))]
      exact (h.hl x hx).congr fun j hj => by
        have := (mem_wl hj).2; have := h.fb
        exact hm _ (by simp only [aHN]; omega) (nS _ (by simp only [aHN]; omega)),
    fun a ha n1 n2 n3 => (hm a ha n1).trans (h.fr a ha n1 n2 n3),
    ju_rt h.regs hr, h.nxb, h.fb, h.ob, h.wr.trans hw⟩


/-- Writing the next used entry `v` to `MS_OUT`. -/
theorem UV.out {nds : List (List Node)} {i rd nx : Nat} {F : List PEnt} {sR t t' : MachineState} {es : List PEnt}
    {out : List Nat} {v : Nat} (h : UV nds i rd F nx sR t es out) (hi : 2 ≤ i) (hi' : i < 412) (hr : RegsPreserved UL t t')
    (h25 : t'.getReg .x25 = t.getReg .x25) (h26 : t'.getReg .x26 = BitVec.ofNat 64 (out.length + 1))
    (hm : ∀ a, t'.getMem a = if a = BitVec.ofNat 64 (aES + 8 * out.length) then BitVec.ofNat 64 v else t.getMem a)
    (hv : v < 2 ^ 64) (ho : out.length + 1 ≤ 11264) :
    UV nds i rd F nx sR t' es (out ++ [v]) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have nd : (s54T nds).Nd i := ⟨hi, by change i < 2 * 412; omega⟩
  have q : aES = 0x130000 := rfl
  have hF : (s54T nds).F = 0xfffca0 := rfl
  have hs : ∀ j, Tab.sa j = 0x110000 + 32 * j := fun _ => rfl
  have hk : ∀ a, a < MEMORY_BYTES → a ≠ aES + 8 * out.length → t'.getMem (BitVec.ofNat 64 a) = t.getMem (BitVec.ofNat 64 a) :=
    fun a ha hne => by rw [hm, if_neg (ne' (by omega) (by omega) hne)]
  have nx := h.nxb
  have fb := h.fb
  have z : ∀ a : Word, a.toNat < 0x2000 → t'.getMem a = t.getMem a := fun a ha => by
    rw [hm, if_neg]; rintro rfl; rw [tn (by omega)] at ha; omega
  refine ⟨SEnv.frameN h.env (fun r hr' => hr r (by revert r hr'; decide)) (fun a ha h0 => hk a ha (by omega))
      (by rw [z _ (by decide)]; exact h.env.z8) (by rw [z _ (by decide)]; exact h.env.z48) (by rw [z _ (by decide)]; exact h.env.z56),
    ⟨⟨(hr _ (by decide)).trans h.at_.1.1, (hr _ (by decide)).trans h.at_.1.2⟩, (hr _ (by decide)).trans h.at_.2.1,
      h25.trans h.at_.2.2⟩,
    S54NodeL.frameZ nd (fun a ha => hk a (s54Own_scr nds (by omega) ha).2 (fun e => by
      have := (s54_own_wrk nds (by omega) ha).1; omega)) h.node,
    (hk _ (by rw [hs]; omega) (by rw [hs]; omega)).trans h.full,
    ?_, by rw [h26, List.length_append, List.length_singleton],
    fun x hx => by
      rw [hk _ (by simp only [aHL]; omega) (by simp only [aHL]; omega)]
      exact (h.hl x hx).congr fun j hj => by
        have := (mem_wl hj).2
        exact hk _ (by simp only [aHN]; omega) (by simp only [aHN]; omega),
    fun a ha n1 n2 n3 => (hk a ha (by omega)).trans (h.fr a ha n1 n2 n3),
    ju_rt h.regs hr, h.nxb, h.fb, by simp only [List.length_append, List.length_singleton]; omega,
    h.wr.trans (wr_if (Or.inr (Or.inl ⟨by omega, by omega⟩)) hm)⟩
  rw [arr_append]
  refine ⟨fun j hj => (hk _ (by have := h.ob; omega) (by omega)).trans (h.arr j hj), ?_⟩
  rw [arr_cons]
  exact ⟨by rw [hm, if_pos rfl], Arr.nil _ _⟩

/-- Appending entry `e` to node `i`. -/
theorem UV.app {nds : List (List Node)} {i rd nx : Nat} {F : List PEnt} {sR t t' : MachineState} {es : List PEnt}
    {out : List Nat} {e : PEnt} (h : UV nds i rd F nx sR t es out) (hi : 2 ≤ i) (hi' : i < 412) (hr : RegsPreserved UL t t')
    (h26 : t'.getReg .x26 = t.getReg .x26) (hA : AtS (s54T nds) t' i (es.length + 1))
    (hN : S54NodeL (s54T nds) t' i rd (es ++ [e]))
    (hm : MemEqOutside [((s54T nds).eb i + 24 * es.length, (s54T nds).eb i + 24 * (es.length + 1)), (Tab.sa i, Tab.sa i + 8)] t t')
    (hlt : es.length < (s54T nds).room i) :
    UV nds i rd F nx sR t' (es ++ [e]) out := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have nd : (s54T nds).Nd i := ⟨hi, by change i < 2 * 412; omega⟩
  obtain ⟨-, eb8, eb0, ebB⟩ := s54_eb_ok nds nd
  have hEH : S54_ENT_HI = 0x58c000 := rfl
  have hs : ∀ j, Tab.sa j = 0x110000 + 32 * j := fun _ => rfl
  have hk : ∀ a, a < MEMORY_BYTES → ¬ ((s54T nds).eb i ≤ a ∧ a < (s54T nds).eb i + 24 * (es.length + 1)) →
      ¬ (Tab.sa i ≤ a ∧ a < Tab.sa i + 8) → t'.getMem (BitVec.ofNat 64 a) = t.getMem (BitVec.ofNat 64 a) := fun a ha n1 n2 =>
    hm _ (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [tn (by omega)]; rcases hr with rfl | rfl <;> dsimp only <;> omega)
  have nx := h.nxb
  have fb := h.fb
  have ob := h.ob
  have rm := (s54_room_le nds nd).1
  have qE : aES = 0x130000 := rfl
  have qL : aHL = 0x118000 := rfl
  have qN : aHN = 0x172000 := rfl
  have zz : ∀ w : Word, w.toNat < 0x2000 → t'.getMem w = t.getMem w := fun w hw => hm _ (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> dsimp only <;> (try rw [hs]) <;> omega)
  refine ⟨SEnv.frameN h.env (fun r hr' => hr r (by revert r hr'; decide)) (fun a ha h0 => hk a ha (by omega) (by rw [hs]; omega))
      ?_ ?_ ?_, by simpa using hA, hN,
    (hk _ (by rw [hs]; omega) (by rw [hs]; omega) (by rw [hs]; omega)).trans h.full,
    fun j hj => (hk _ (by have := h.ob; omega) (by omega) (by rw [hs]; omega)).trans (h.arr j hj),
    h26.trans h.s10,
    fun x hx => by
      rw [hk _ (by omega) (by omega) (by rw [hs]; omega)]
      exact (h.hl x hx).congr fun j hj => by
        have := (mem_wl hj).2
        exact hk _ (by omega) (by omega) (by rw [hs]; omega),
    fun a ha n1 n2 n3 => ?_,
    ju_rt h.regs hr, h.nxb, h.fb, h.ob, h.wr.trans (wr_rng hm fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> dsimp only <;> (try rw [hs]) <;> omega)⟩
  · rw [zz _ (by decide)]; exact h.env.z8
  · rw [zz _ (by decide)]; exact h.env.z48
  · rw [zz _ (by decide)]; exact h.env.z56
  · refine (hk a ha (fun c => n3 (.inr ⟨nd, .inl ⟨c.1, by omega⟩⟩)) (fun c => n3 (.inl ⟨c.1, by omega⟩))).trans (h.fr a ha n1 n2 n3)

-- (JY1)

/-! # Join, use phase: helpers -/

theorem UV.blk {nds : List (List Node)} {i rd nx : Nat} {F : List PEnt} {sR t t' : MachineState} {es : List PEnt}
    {out : List Nat} (h : UV nds i rd F nx sR t es out) (hi : 2 ≤ i) (hi' : i < 412) (hr : RegsPreserved UL t t')
    (h25 : t'.getReg .x25 = t.getReg .x25) (h26 : t'.getReg .x26 = t.getReg .x26) (hm : ∀ a, t'.getMem a = t.getMem a) :
    UV nds i rd F nx sR t' es out :=
  h.nop hi hi' hr h25 h26 (fun a _ _ => hm _) ((hm _).trans h.env.z8) ((hm _).trans h.env.z48) ((hm _).trans h.env.z56) (fun a _ => hm a)

theorem UV.kid {nds : List (List Node)} {i rd nx : Nat} {F : List PEnt} {sR t : MachineState} {es : List PEnt}
    {out : List Nat} (h : UV nds i rd F nx sR t es out) (hi : 2 ≤ i) (hi' : i < 412) {j a : Nat}
    (hj : j = 2 * i ∨ j = 2 * i + 1) (ha : S54Own (s54T nds) j a) :
    t.getMem (BitVec.ofNat 64 a) = sR.getMem (BitVec.ofNat 64 a) :=
  h.fr a (s54Own_scr nds (by omega) ha).2 (s54Own_scr nds (by omega) ha).1
    (fun h' => (s54_own_wrk nds (by omega) ha).1 (Or.inl h'))
    (fun h' => absurd (s54T_sep nds j i a (by omega) (by omega) (by omega) (by omega) ha h') (by omega))

/-- A write to the scratch frame. -/
theorem UV.scrw {nds : List (List Node)} {i rd nx : Nat} {F : List PEnt} {sR t t' : MachineState} {es : List PEnt}
    {out : List Nat} (h : UV nds i rd F nx sR t es out) (hi : 2 ≤ i) (hi' : i < 412) (hr : RegsPreserved UL t t')
    (h25 : t'.getReg .x25 = t.getReg .x25) (h26 : t'.getReg .x26 = t.getReg .x26) {z : Nat} (hz1 : 112 ≤ z) (hz2 : z + 8 ≤ 144)
    {w : Word} (hm : ∀ a, t'.getMem a = if a = BitVec.ofNat 64 (0xfffca0 + z) then w else t.getMem a) :
    UV nds i rd F nx sR t' es out := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  refine h.nop hi hi' hr h25 h26 (fun a ha hS => ?_) ?_ ?_ ?_ (wr_if (Or.inr (Or.inr ⟨by omega, by omega⟩)) hm)
  · rw [hm, if_neg]; intro e; apply hS
    have := congrArg BitVec.toNat e; rw [tn ha.le, tn (by omega)] at this; subst this
    exact ju_scrF nds ⟨by omega, by omega⟩
  · rw [hm, if_neg (ne' (by omega) (by omega) (by omega))]; exact h.env.z8
  · rw [hm, if_neg (ne' (by omega) (by omega) (by omega))]; exact h.env.z48
  · rw [hm, if_neg (ne' (by omega) (by omega) (by omega))]; exact h.env.z56

theorem ju_hu48 (s : MachineState) (eb y : Nat) :
    (UnOp.ld LoadKind.hu 6).eval (s.getMem (BitVec.ofNat 64 (eb + 24 * y + 16))) = BitVec.ofNat 64 (fld 48 s eb y) := by
  apply BitVec.eq_of_toNat_eq
  rw [hu_fld, tnat (by unfold fld; have := Nat.mod_lt (Sr.lw s eb y / 2 ^ 48) (show 0 < 2 ^ 16 by decide); omega)]
  rfl

theorem ju_sh3 (y b : Nat) (hy : y < 2 ^ 20) :
    BitVec.ofNat 64 y <<< ((3#64 : Word).toNat % 64) + BitVec.ofNat 64 b = BitVec.ofNat 64 (b + 8 * y) := by
  rw [BitVec.add_comm, show ((3#64 : Word).toNat % 64) = 3 from rfl, shl_nat b y 3 (by omega)]
  norm_num

theorem ju_spv {nds : List (List Node)} {t : MachineState} (h : SEnv nds t) (z : Nat) :
    t.getReg .x2 + BitVec.ofNat 64 z = BitVec.ofNat 64 (0xfffca0 + z) := by
  rw [h.sp]; exact ad8 _ _

theorem ju_mkL {F : List PEnt} {x y : Nat} : mark F x y ≤ F.length := by
  unfold mark; split
  · rename_i j hj; have := (List.findIdx?_eq_some_iff_getElem.1 hj).1; omega
  · omega

theorem ju_okS (z : Nat) (h1 : z % 8 = 0) (h2 : z + 8 ≤ 0x360) : OK (BitVec.ofNat 64 (0xfffca0 + z)) :=
  ok_hi (by omega) (by simp only [VM_HI]; omega) (by simp only [MEMORY_BYTES]; omega)

-- (JY2)


/-! # Join, use phase: the loop over the right partners of `x0` (ms 181–208) -/

set_option maxHeartbeats 4000000 in
theorem ju_y {nds : List (List Node)} {c : Ctx} (plain : Signer.Plain c) {i rd nx k x x0 : Nat} {F : List PEnt}
    {l r : PSt} {ur : List Nat} {sR : MachineState} (G : UK nds i l r F ur sR)
    (hq : IsAsk (c.ask k x 0) ((s54T nds).hdJ i) (s54T nds).x2) (hx : x0 < l.es.length) :
    ∀ (ys : List Nat) {s : MachineState} {es : List PEnt} {out : List Nat} {done : List (Nat × Nat)},
      (∀ y ∈ ys, y < r.es.length) → s.pc = ad MB 181 → UV nds i rd F nx sR s es out →
      s.getReg .x27 = BitVec.ofNat 64 (x0 + 1) → s.getMem (BitVec.ofNat 64 (0xfffca0 + 112)) = BitVec.ofNat 64 (hd1 ys) →
      Chain 48 sR ((s54T nds).eb (2 * i + 1)) ys → Wds s aMK 6144 (mark F x0) → out.length ≤ (s54T nds).cap i →
      UseI F done es out → (done ++ ys.map fun y => (x0, y)).Nodup →
      AmtS s (useP c k x l r F ((ys.map fun y => (x0, y)).take ((s54T nds).cap i - out.length)) es out)
        (cE54 * min ys.length ((s54T nds).cap i - out.length) + 10) fun t y _ m =>
        t.pc = ad MB 209 ∧ UV nds i rd F nx sR t y.1 y.2 ∧ t.getReg .x27 = BitVec.ofNat 64 (x0 + 1) ∧
        Wds t aMK 6144 (mark F x0) ∧
        UseI F (done ++ (ys.map fun y => (x0, y)).take ((s54T nds).cap i - out.length)) y.1 y.2 ∧
        y.1.length = es.length + m := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hV : VM_LO = 0xf80000 := rfl
  have hVH : VM_HI = 0xfc0000 := rfl
  have hEH : S54_ENT_HI = 0x58c000 := rfl
  have q1 : aMK = 0x124000 := rfl
  have qE : aES = 0x130000 := rfl
  have hs : ∀ j, Tab.sa j = 0x110000 + 32 * j := fun _ => rfl
  have i2 := G.i2
  have i4 := G.i4
  have nd : (s54T nds).Nd i := ⟨i2, by change i < 2 * 412; omega⟩
  have nl : (s54T nds).Nd (2 * i) := ⟨by omega, by change 2 * i < 2 * 412; omega⟩
  have nr : (s54T nds).Nd (2 * i + 1) := ⟨by omega, by change 2 * i + 1 < 2 * 412; omega⟩
  obtain ⟨-, el8, el0, elB⟩ := s54_eb_ok nds nl
  obtain ⟨-, er8, er0, erB⟩ := s54_eb_ok nds nr
  have rml := (s54_room_le nds nl).1
  have rmr := (s54_room_le nds nr).1
  have rmi : (s54T nds).room i = 2 * (s54T nds).cap i := if_pos (show i < 412 by omega)
  have cpi := (s54_room_le nds nd).1
  have rl := G.rl
  have rr := G.rr
  have rl6 := (s54_room_le nds nl).2.2.1 (by omega)
  have rr6 := (s54_room_le nds nr).2.2.1 (by omega)
  have fc := G.fc
  have lgi := ju_lg i (by omega) i4
  have rowv : (s54T nds).row i = 0xfffd30 + 64 * i.log2 := rfl
  obtain ⟨kind, layer, w, j1, j2, stp, hhd, hw1, hqq⟩ := hq
  have w0 : BitVec.ofNat 64 w = 0#64 := hw1.symm.trans rfl
  have pl : ∀ k i a, c.finish k i a = pure (merkleNodeOf a, 0) := plain
  intro ys
  induction ys with
  | nil =>
    intro s es out done _ hpc hU r27 h112 _ hW hn hI _
    obtain ⟨s1, B1, x7⟩ := ju_bY s hpc (by rw [ju_spv hU.env]; exact ju_okS 112 (by omega) (by omega))
    rw [ju_spv hU.env, h112, if_pos (show BitVec.ofNat 64 (hd1 []) = 0#64 from rfl)] at B1
    rw [List.map_nil, List.take_nil, useP, List.append_nil]
    refine (AmtS.steps (k1 := 2) (K := 0) B1.run le_rfl (AmtS.pure ?_)).mono (by omega) fun _ _ _ _ _ h => h
    exact ⟨B1.pc, hU.blk i2 i4 (ju_ru B1.regs) (B1.regs _ (by decide)) (B1.regs _ (by decide)) B1.mem,
      (B1.regs _ (by decide)).trans r27, fun j hj => (B1.mem _).trans (hW j hj), hI, rfl⟩
  | cons y ys ih =>
    intro s es out done hys hpc hU r27 h112 hC hW hn hI hnd
    have hy : y < r.es.length := hys y List.mem_cons_self
    have ho : out.length ≤ 11264 := by omega
    -- ms 181–182
    obtain ⟨s1, B1, x7⟩ := ju_bY s hpc (by rw [ju_spv hU.env]; exact ju_okS 112 (by omega) (by omega))
    have hne : ¬ BitVec.ofNat 64 (hd1 (y :: ys)) = 0#64 := by
      simp only [hd1]; intro h; have := congrArg BitVec.toNat h; rw [tnat (by omega)] at this; simp at this
    rw [ju_spv hU.env, h112, if_neg hne] at B1
    rw [ju_spv hU.env, h112] at x7
    have U1 := hU.blk i2 i4 (ju_ru B1.regs) (B1.regs _ (by decide)) (B1.regs _ (by decide)) B1.mem
    -- ms 183
    obtain ⟨s2, n2, hn2, run2, pc2, x5c, rg2, m2⟩ := ju_cap (k := 183) (w := 0x2bc000ef#32) (off := 700#21) (by decide)
      (by decide) rfl (by decide) B1.pc U1.env (by omega) i4 U1.at_.1
    have U2 := U1.blk i2 i4 (ju_ru rg2) (rg2 _ (by decide)) (rg2 _ (by decide)) m2
    -- ms 184
    obtain ⟨s3, B3⟩ := ju_bY2 s2 pc2
    rw [U2.s10, x5c] at B3
    have U3 := U2.blk i2 i4 (ju_ru B3.regs) (B3.regs _ (by decide)) (B3.regs _ (by decide)) B3.mem
    have r27c : s3.getReg .x27 = BitVec.ofNat 64 (x0 + 1) :=
      (B3.regs _ (by decide)).trans ((rg2 _ (by decide)).trans ((B1.regs _ (by decide)).trans r27))
    have W3 : Wds s3 aMK 6144 (mark F x0) := fun j hj => by rw [B3.mem, m2, B1.mem]; exact hW j hj
    by_cases full : out.length = (s54T nds).cap i
    · rw [if_pos (by rw [full])] at B3
      rw [show (s54T nds).cap i - out.length = 0 by omega, List.take_zero, useP, List.append_nil]
      refine (AmtS.steps (k1 := 2 + n2 + 1) (K := 0) ((B1.run.trans run2).trans B3.run) (by omega)
        (AmtS.pure ?_)).mono (by omega) fun _ _ _ _ _ h => h
      exact ⟨B3.pc, U3, r27c, W3, hI, rfl⟩
    rw [if_neg (fun e => full ((ofNat_inj (by omega) (by omega)).1 e))] at B3
    obtain ⟨d, hd⟩ : ∃ d, (s54T nds).cap i - out.length = d + 1 := ⟨(s54T nds).cap i - out.length - 1, by omega⟩
    have hd' : (s54T nds).cap i - (out.length + 1) = d := by omega
    -- ms 185–189
    have x7c : s3.getReg .x7 = BitVec.ofNat 64 (y + 1) := (B3.regs _ (by decide)).trans ((rg2 _ (by decide)).trans x7)
    obtain ⟨s4, run4, pc4, rg4, x10d, x11d, m4⟩ := ju_bM s3 B3.pc (by rw [ju_spv U3.env]; exact ju_okS 128 (by omega) (by omega))
    rw [r27c, sub1 x0 (by omega)] at x10d
    rw [x7c, sub1 y (by omega)] at x11d
    rw [r27c, x7c, sub1 x0 (by omega), sub1 y (by omega), ju_spv U3.env, show ((16#64 : Word).toNat % 64) = 16 from rfl,
      bv_or_shift_eq_add (by omega) (by omega) (by omega)] at m4
    have U4 := U3.scrw i2 i4 (ju_ru rg4) (rg4 _ (by decide)) (rg4 _ (by decide)) (by omega) (by omega) m4
    have W4 : Wds s4 aMK 6144 (mark F x0) := fun j hj => by
      rw [m4, if_neg (ne' (by omega) (by omega) (by omega))]; exact W3 j hj
    -- ms 190–193
    have a5 : s4.getReg .x11 <<< ((3#64 : Word).toNat % 64) + 1196032#64 = BitVec.ofNat 64 (aMK + 8 * y) := by
      rw [x11d]; exact ju_sh3 y _ (by omega)
    obtain ⟨s5, B5, x5m⟩ := ju_bM2 s4 pc4 (by rw [a5]; exact ok_lo (by omega) (by omega))
    rw [a5, W4 y (by omega)] at x5m
    have U5 := U4.blk i2 i4 (ju_ru B5.regs) (B5.regs _ (by decide)) (B5.regs _ (by decide)) B5.mem
    -- ms 194
    obtain ⟨s6, run6, pc6, a10, a11, rg6, m6⟩ := ju_kids (k := 194) (w := 0x300000ef#32) (off := 768#21) (by decide)
      (by decide) rfl (by decide) B5.pc U5.env i2 i4 U5.at_.1 ((B5.regs _ (by decide)).trans x10d)
      ((B5.regs _ (by decide)).trans x11d)
    have U6 := U5.blk i2 i4 (ju_ru rg6) (rg6 _ (by decide)) (rg6 _ (by decide)) m6
    -- ms 195–198
    have b16 : s6.getReg .x11 + 16#64 = BitVec.ofNat 64 ((s54T nds).eb (2 * i + 1) + 24 * y + 16) := by
      rw [a11]; exact ad8 _ _
    obtain ⟨s7, run7, pc7, rg7, x6m, m7⟩ := ju_bN s6 pc6 (by rw [ju_spv U6.env]; exact ju_okS 112 (by omega) (by omega))
      (by rw [a11, tn (by omega)]; omega) (by rw [a11, ad8]; exact ok_sub_lo (by omega) (by omega))
    have own16 : S54Own (s54T nds) (2 * i + 1) ((s54T nds).eb (2 * i + 1) + 24 * y + 16) :=
      Or.inr ⟨nr, Or.inl ⟨by omega, by omega⟩⟩
    have nxt : (UnOp.ld LoadKind.hu 6).eval (s6.getMem (s6.getReg .x11 + 16#64)) = BitVec.ofNat 64 (hd1 ys) := by
      rw [b16, ju_hu48, ← hC.1]; unfold fld Sr.lw; rw [U6.kid i2 i4 (Or.inr rfl) own16]
    rw [nxt, ju_spv U6.env] at m7
    have x5k : s6.getReg .x5 = BitVec.ofNat 64 (mark F x0 y) := (rg6 _ (by decide)).trans x5m
    rw [x5k] at pc7 x6m
    have U7 := U6.scrw i2 i4 (ju_ru rg7) (rg7 _ (by decide)) (rg7 _ (by decide)) (by omega) (by omega) m7
    have W7 : Wds s7 aMK 6144 (mark F x0) := fun j hj => by
      rw [m7, if_neg (ne' (by omega) (by omega) (by omega)), m6, B5.mem]; exact W4 j hj
    have r27g : s7.getReg .x27 = BitVec.ofNat 64 (x0 + 1) := by
      rw [rg7 _ (by decide), rg6 _ (by decide), B5.regs _ (by decide), rg4 _ (by decide), r27c]
    have v112 : s7.getMem (BitVec.ofNat 64 (0xfffca0 + 112)) = BitVec.ofNat 64 (hd1 ys) := by rw [m7, if_pos rfl]
    have nd' : ((done ++ [(x0, y)]) ++ ys.map fun y => (x0, y)).Nodup := by rw [List.append_assoc]; exact hnd
    have mn : min (y :: ys).length ((s54T nds).cap i - out.length) = min ys.length d + 1 := by
      rw [List.length_cons, hd]; omega
    have mk := ju_mkL (F := F) (x := x0) (y := y)
    rw [mn, hd, List.map_cons, List.take_succ_cons, useP_cons]
    -- writing the index to `MS_OUT` (ms 203–208)
    have putO : ∀ {t : MachineState} {es' : List PEnt} {v : Nat}, t.pc = ad MB 203 → UV nds i rd F nx sR t es' out →
        t.getReg .x6 = BitVec.ofNat 64 v → v < 2 ^ 64 → t.getReg .x27 = BitVec.ofNat 64 (x0 + 1) →
        t.getMem (BitVec.ofNat 64 (0xfffca0 + 112)) = BitVec.ofNat 64 (hd1 ys) → Wds t aMK 6144 (mark F x0) →
        ∃ u, SafeSteps s54KgImage t 6 6 u ∧ u.pc = ad MB 181 ∧ UV nds i rd F nx sR u es' (out ++ [v]) ∧
          u.getReg .x27 = BitVec.ofNat 64 (x0 + 1) ∧
          u.getMem (BitVec.ofNat 64 (0xfffca0 + 112)) = BitVec.ofNat 64 (hd1 ys) ∧ Wds u aMK 6144 (mark F x0) := by
      intro t es' v hp hU' h6 hv h27 h12 hW'
      have aO : t.getReg .x26 <<< ((3#64 : Word).toNat % 64) + 1245184#64 = BitVec.ofNat 64 (aES + 8 * out.length) := by
        rw [hU'.s10]; exact ju_sh3 _ _ (by omega)
      obtain ⟨u, runu, pcu, rgu, x26u, mu⟩ := ju_bR t hp (by rw [aO]; exact ok_lo (by omega) (by omega))
      rw [aO, h6] at mu
      rw [hU'.s10] at x26u
      have mo : ∀ a, a < MEMORY_BYTES → a < aES ∨ aES + 8 * 11264 ≤ a →
          u.getMem (BitVec.ofNat 64 a) = t.getMem (BitVec.ofNat 64 a) :=
        fun a hb ha => by
          rw [mu, if_neg]; intro e; have := congrArg BitVec.toNat e
          rw [tn hb.le, tn (by omega)] at this; omega
      refine ⟨u, runu, pcu, hU'.out i2 i4 (ju_ru rgu) (rgu _ (by decide)) (by rw [x26u]; exact add_nat _ _) mu hv (by omega),
        (rgu _ (by decide)).trans h27, (mo _ (by omega) (by omega)).trans h12,
        fun j hj => (mo _ (by omega) (by omega)).trans (hW' j hj)⟩
    have runA := (((((B1.run.trans run2).trans B3.run).trans run4).trans B5.run).trans run6).trans run7
    by_cases hm0 : mark F x0 y = 0
    swap
    · -- a known entry
      rw [if_neg hm0]
      rw [if_neg (fun e => hm0 ((ofNat_inj (by omega) (by omega)).1 (e.trans rfl)))] at pc7
      have x6v : s7.getReg .x6 = BitVec.ofNat 64 (mark F x0 y - 1) := by
        rw [x6m, ← sub1 (mark F x0 y - 1) (by omega), Nat.sub_add_cancel (by omega)]
      obtain ⟨s8, run8, pc8, U8, r8, h8, W8⟩ := putO pc7 U7 x6v (by omega) r27g v112 W7
      have IH := ih (s := s8) (fun z hz => hys z (List.mem_cons_of_mem _ hz)) pc8 U8 r8 h8 hC.2 W8
        (by rw [List.length_append, List.length_singleton]; omega) (hI.known hm0) nd'
      rw [List.length_append, List.length_singleton, hd'] at IH
      refine (AmtS.steps (k1 := 2 + n2 + 1 + 5 + 4 + 12 + 4 + 6) (K := cE54 * min ys.length d + 10) (runA.trans run8)
        (by omega) (IH.mono le_rfl ?_)).mono (by simp only [cE54]; omega) fun _ _ _ _ _ h => h
      rintro t' z k' m' hk' ⟨w1, w2, w3, w4, w5, w6⟩
      exact ⟨w1, w2, w3, w4, by rw [List.append_assoc] at w5; exact w5, w6⟩
    -- a new entry
    rw [if_pos hm0]
    rw [if_pos (by rw [hm0])] at pc7
    -- ms 199: `jal ms_hjoin`
    obtain ⟨s8, run8, pc8, ra8, rg8, m8⟩ := bcall (k := 199) (w := 0x318000ef#32) (off := 792#21) (tgt := S54_PC_ms_hjoin)
      (by decide) (by decide) rfl (by decide) s7 pc7
    have U8 := U7.blk i2 i4 (ju_ru rg8) (rg8 _ (by decide)) (rg8 _ (by decide)) m8
    have E8 := U8.env
    have x10e : s8.getReg .x10 = BitVec.ofNat 64 ((s54T nds).eb (2 * i) + 24 * x0) := by
      rw [rg8 _ (by decide), rg7 _ (by decide), a10]
    have x11e : s8.getReg .x11 = BitVec.ofNat 64 ((s54T nds).eb (2 * i + 1) + 24 * y) := by
      rw [rg8 _ (by decide), rg7 _ (by decide), a11]
    have x8e : s8.getReg .x8 = BitVec.ofNat 64 i := U8.at_.1.1
    have x9e : s8.getReg .x9 = BitVec.ofNat 64 ((s54T nds).row i) := U8.at_.1.2
    have EL := ents_own54 nl rl (fun a ha => U8.kid i2 i4 (Or.inl rfl) ha) G.el
    have ER := ents_own54 nr rr (fun a ha => U8.kid i2 i4 (Or.inr rfl) ha) G.er
    obtain ⟨⟨L0, L1, LH⟩, -⟩ := EL x0 hx
    obtain ⟨⟨R0, R1, RH⟩, -⟩ := ER y hy
    have sp120 : s8.getReg .x2 + 120#64 = BitVec.ofNat 64 (0xfffca0 + 120) := ju_spv E8 120
    have r48 : s8.getReg .x9 + 48#64 = BitVec.ofNat 64 ((s54T nds).row i + 8 * 6) := by rw [x9e]; exact ad8 _ _
    have H := s54_ms_hjoin_safe s8 pc8 kind layer j1 j2 stp (l.at' x0) (r.at' y) E8.gp E8.z8 E8.z48 E8.z56 LH RH
      (by rw [sp120]; exact ju_okS 120 (by omega) (by omega)) (by rw [sp120, tn (by omega)]; omega)
      (by rw [sp120, tn (by omega)]; omega)
      (by rw [x10e]; exact ok_lo (by omega) (by omega)) (by rw [x10e, ad8]; exact ok_lo (by omega) (by omega))
      (by rw [x11e]; exact ok_lo (by omega) (by omega)) (by rw [x11e, ad8]; exact ok_lo (by omega) (by omega))
      (by rw [r48, rowv]; exact ok_hi (by omega) (by omega) (by omega))
      (by rw [x10e, sp120]; exact ne' (by omega) (by omega) (by omega))
      (by rw [x10e, sp120, ad8]; exact ne' (by omega) (by omega) (by omega))
      (by rw [x11e, sp120]; exact ne' (by omega) (by omega) (by omega))
      (by rw [x11e, sp120, ad8]; exact ne' (by omega) (by omega) (by omega))
      (by rw [r48, sp120, rowv]; exact ne' (by omega) (by omega) (by omega))
      (by rw [x10e]; exact L0) (by rw [x10e, ad8]; exact L1) (by rw [x11e]; exact R0) (by rw [x11e, ad8]; exact R1)
      (by rw [x8e, r48, rowW54 E8 (by omega) (by omega) (by omega), ← lz_w6 nds (by omega)]; exact hhd)
    dsimp only at H
    have hask : askP c k x l r (x0, y) = hQuery (wireCircuit 1 le_rfl kind layer 0 j1 j2 stp [l.at' x0, r.at' y]) >>=
        fun a => pure (⟨merkleNodeOf a, x0, y, 0⟩ : PEnt) := by
      simp only [askP, pl, pure_bind, hqq, lz_wc0 w0]
    rw [hask, bind_assoc]
    simp only [pure_bind]
    have H' := AmtS.of_run (k1 := 33) (n := 1) (Q := fun t a _ bl => bl = 1 ∧ t.pc = ad MB 200 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧ t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧
        t.getMem 0x1008#64 = 0#64 ∧ t.getMem 0x1030#64 = 0#64 ∧ t.getMem 0x1038#64 = 0#64 ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x15, .x16] s8 t ∧
        MemEqOutside [((s8.getReg .x2 + 120#64).toNat, (s8.getReg .x2 + 120#64).toNat + 8),
          (0x1000, 0x1008), (0x1010, 0x1030), (0x1040, 0x1060)] s8 t) H le_rfl
      (fun t a c ⟨h1, h2, h3, h12, z1, z2, z3, h9, h10, hc⟩ _ => by
        subst hc; exact ⟨rfl, rfl, by rw [h1, ra8], h2, h3, z1, z2, z3, h9, h10⟩)
    refine (AmtS.steps (k1 := 2 + n2 + 1 + 5 + 4 + 12 + 4 + 1) (K := 33 + (21 + (cE54 * min ys.length d + 10)))
      (runA.trans run8) (by omega) (AmtS.bind H' (by omega) ?_)).mono (by simp only [cE54]; omega) fun _ _ _ _ _ h => h
    rintro s9 a k9 n9 hk9 ⟨rfl, pc9, v10, v11, z1, z2, z3, g9, o9⟩
    have hF : (s54T nds).F = 0xfffca0 := rfl
    have o9n : ∀ a : Nat, a < MEMORY_BYTES → (a < 0xfffca0 + 120 ∨ 0xfffca0 + 128 ≤ a) → (a < 0x1000 ∨ 0x1060 ≤ a) →
        s9.getMem (BitVec.ofNat 64 a) = s8.getMem (BitVec.ofNat 64 a) := fun a ha h1 h2 => o9 _ (by
      intro rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
      rw [tn ha.le]; rcases hrg with rfl | rfl | rfl | rfl <;> dsimp only <;> (try rw [sp120, tn (by omega)]) <;> omega)
    have U9 := U8.nop i2 i4 (ju_ru g9) (g9 _ (by decide)) (g9 _ (by decide))
      (fun a ha hS => o9n a ha (by unfold Scr at hS; rw [hF] at hS; omega) (by unfold Scr at hS; rw [hF] at hS; omega)) z1 z2 z3
      (wr_rng o9 fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> (try rw [sp120, tn (by omega)]) <;> omega)
    -- ms 200
    obtain ⟨s10, B10, x12v⟩ := ju_bP s9 pc9 (by rw [ju_spv U9.env]; exact ju_okS 128 (by omega) (by omega))
    rw [ju_spv U9.env, o9n _ (by omega) (by omega) (by omega), m8, m7, if_neg (ne' (by omega) (by omega) (by omega)), m6,
      B5.mem, m4, if_pos rfl] at x12v
    have U10 := U9.blk i2 i4 (ju_ru B10.regs) (B10.regs _ (by decide)) (B10.regs _ (by decide)) B10.mem
    -- ms 201: `jal ms_append`
    obtain ⟨s11, run11, pc11, ra11, rg11, m11⟩ := bcall (k := 201) (w := 0x3d0000ef#32) (off := 976#21)
      (tgt := S54_PC_ms_append) (by decide) (by decide) rfl (by decide) s10 B10.pc
    have U11 := U10.blk i2 i4 (ju_ru rg11) (rg11 _ (by decide)) (rg11 _ (by decide)) m11
    have sz := hI.size
    have ln := hI.len
    have hlt : es.length < (s54T nds).room i := by omega
    obtain ⟨s12, run12, pc12, A12, N12, rg12, mo12⟩ := lz_app (e := ⟨merkleNodeOf a, x0, y, 0⟩) pc11 U11.env nd U11.at_
      U11.node hlt (by rw [rg11 _ (by decide), B10.regs _ (by decide), v10])
      (by rw [rg11 _ (by decide), B10.regs _ (by decide), v11]) (merkle_hiBit_zero (inMerkle_merkleNodeOf a))
      (by rw [rg11 _ (by decide), x12v, Nat.mul_comm]) (by dsimp only; omega) (by dsimp only; omega)
    rw [ra11] at pc12
    have U12 := U11.app i2 i4 (ju_ru rg12) (rg12 _ (by decide)) A12 N12 mo12 hlt
    -- ms 202
    obtain ⟨s13, B13, x6q⟩ := ju_bQ s12 pc12
    rw [A12.2.2, sub1 _ (by omega)] at x6q
    have U13 := U12.blk i2 i4 (ju_ru B13.regs) (B13.regs _ (by decide)) (B13.regs _ (by decide)) B13.mem
    obtain ⟨-, ei8, ei0, eiB⟩ := s54_eb_ok nds nd
    have mo12' : ∀ a : Nat, a < MEMORY_BYTES → (a < 0x110000 ∨ (0x113380 ≤ a ∧ a < 0x190000) ∨ 0x58c000 ≤ a) →
        s12.getMem (BitVec.ofNat 64 a) = s11.getMem (BitVec.ofNat 64 a) := fun a ha h1 => mo12 _ (by
      intro rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
      rw [tn ha.le]; rcases hrg with rfl | rfl <;> dsimp only <;> (try rw [hs]) <;> omega)
    have q13 : ∀ a : Nat, a < MEMORY_BYTES → (a < 0x110000 ∨ (0x113380 ≤ a ∧ a < 0x190000) ∨ 0x58c000 ≤ a) → (a < 0xfffca0 + 120 ∨ 0xfffca0 + 128 ≤ a) →
        (a < 0x1000 ∨ 0x1060 ≤ a) → s13.getMem (BitVec.ofNat 64 a) = s8.getMem (BitVec.ofNat 64 a) := fun a ha h1 h2 h3 => by
      rw [B13.mem, mo12' a ha h1, m11, B10.mem, o9n a ha h2 h3]
    obtain ⟨s14, run14, pc14, U14, r14, h14, W14⟩ := putO B13.pc U13 x6q (by omega)
      (by rw [B13.regs _ (by decide), rg12 _ (by decide), rg11 _ (by decide), B10.regs _ (by decide), g9 _ (by decide),
        rg8 _ (by decide), r27g])
      (by rw [q13 _ (by omega) (by omega) (by omega) (by omega), m8, v112])
      (fun j hj => by rw [q13 _ (by omega) (by omega) (by omega) (by omega), m8]; exact W7 j hj)
    have hnd2 : (x0, y) ∉ done := fun h => by
      have := List.nodup_append.1 hnd
      exact this.2.2 (x0, y) h (x0, y) (List.mem_map.2 ⟨y, List.mem_cons_self, rfl⟩) rfl
    have IH := ih (s := s14) (fun z hz => hys z (List.mem_cons_of_mem _ hz)) pc14 U14 r14 h14 hC.2 W14
      (by rw [List.length_append, List.length_singleton]; omega) (hI.ask hm0 hnd2 rfl) nd'
    rw [List.length_append, List.length_singleton, hd'] at IH
    refine (AmtS.steps (k1 := 1 + 1 + 12 + 1 + 6) (K := cE54 * min ys.length d + 10)
      ((((B10.run.trans run11).trans run12).trans B13.run).trans run14) (by omega) (IH.mono le_rfl ?_)).mono (by omega)
      fun _ _ _ _ _ h => h
    rintro t' z k' m' hk' ⟨w1, w2, w3, w4, w5, w6⟩
    refine ⟨w1, w2, w3, w4, by rw [List.append_assoc] at w5; exact w5, ?_⟩
    rw [w6, List.length_append, List.length_singleton]; omega

-- (JX1)


/-! # Join, use phase: the loop over the left usable entries (ms 164–216) -/

/-- A step that writes scratch and the marks only. -/
theorem UV.mkw {nds : List (List Node)} {i rd nx : Nat} {F : List PEnt} {sR t t' : MachineState} {es : List PEnt}
    {out : List Nat} (h : UV nds i rd F nx sR t es out) (hi : 2 ≤ i) (hi' : i < 412) (hr : RegsPreserved UL t t')
    (h25 : t'.getReg .x25 = t.getReg .x25) (h26 : t'.getReg .x26 = t.getReg .x26)
    (hm : ∀ a, a < MEMORY_BYTES → ¬ Scr (s54T nds) a → ¬ (0x124000 ≤ a ∧ a < 0x130000) →
      t'.getMem (BitVec.ofNat 64 a) = t.getMem (BitVec.ofNat 64 a))
    (z1 : t'.getMem 0x1008#64 = 0#64) (z2 : t'.getMem 0x1030#64 = 0#64) (z3 : t'.getMem 0x1038#64 = 0#64)
    (hw : MemEqOutside (S54Wr (s54T nds)) t t') :
    UV nds i rd F nx sR t' es out := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have nd : (s54T nds).Nd i := ⟨hi, by change i < 2 * 412; omega⟩
  have hF : (s54T nds).F = 0xfffca0 := rfl
  have nS : ∀ a, a < 0x1000 ∨ (0x1060 ≤ a ∧ a < 0xfffca0 + 112) ∨ 0xfffca0 + 144 ≤ a → ¬ Scr (s54T nds) a := fun a ha hs => by
    unfold Scr at hs; rw [hF] at hs; omega
  have hs : ∀ j, Tab.sa j = 0x110000 + 32 * j := fun _ => rfl
  have qE : aES = 0x130000 := rfl
  have qL : aHL = 0x118000 := rfl
  have qN : aHN = 0x172000 := rfl
  have ob := h.ob
  have nx := h.nxb
  have fb := h.fb
  refine ⟨SEnv.frameN h.env (fun r hr' => hr r (by revert r hr'; decide))
      (fun a ha h0 => hm a ha (nS a (by omega)) (by omega)) z1 z2 z3,
    ⟨⟨(hr _ (by decide)).trans h.at_.1.1, (hr _ (by decide)).trans h.at_.1.2⟩, (hr _ (by decide)).trans h.at_.2.1,
      h25.trans h.at_.2.2⟩,
    S54NodeL.frameZ nd (fun a ha => hm a (s54Own_scr nds (by omega) ha).2 (s54Own_scr nds (by omega) ha).1
      (fun c => (s54_own_wrk nds (by omega) ha).1 (Or.inl ⟨by omega, by omega⟩))) h.node,
    (hm _ (by rw [hs]; omega) (nS _ (by rw [hs]; omega)) (by rw [hs]; omega)).trans h.full,
    fun j hj => (hm _ (by omega) (nS _ (by omega)) (by omega)).trans (h.arr j hj),
    h26.trans h.s10,
    fun x hx => by
      rw [hm _ (by omega) (nS _ (by omega)) (by omega)]
      exact (h.hl x hx).congr fun j hj => by
        have := (mem_wl hj).2
        exact hm _ (by omega) (nS _ (by omega)) (by omega),
    fun a ha n1 n2 n3 => (hm a ha n1 (by omega)).trans (h.fr a ha n1 n2 n3),
    ju_rt h.regs hr, h.nxb, h.fb, h.ob, h.wr.trans hw⟩

theorem ju_ents_pre {s : MachineState} {eb : Nat} {F es : List PEnt} (h : EntsAt s eb es) (hp : F <+: es) :
    EntsAt s eb F := fun j hj => by
  obtain ⟨t, rfl⟩ := hp
  have := h j (by rw [List.length_append]; omega)
  rwa [List.getD_append _ _ _ _ hj] at this

theorem ju_ofn (w : Word) : w = BitVec.ofNat 64 w.toNat :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])

-- (JX2)


/-! # Join, use phase: the loop over the left usable entries (ms 164–216) -/

set_option maxHeartbeats 8000000 in
theorem ju_x {nds : List (List Node)} {c : Ctx} (plain : Signer.Plain c) {i rd nx k x : Nat} {F : List PEnt}
    {l r : PSt} {ur : List Nat} {sR : MachineState} (G : UK nds i l r F ur sR)
    (hq : IsAsk (c.ask k x 0) ((s54T nds).hdJ i) (s54T nds).x2) (hnx : nx = l.es.length) :
    ∀ (xs : List Nat) {s : MachineState} {es : List PEnt} {out : List Nat} {done : List (Nat × Nat)},
      (∀ x ∈ xs, x < l.es.length) → s.pc = ad MB 164 → UV nds i rd F nx sR s es out →
      s.getReg .x27 = BitVec.ofNat 64 (hd1 xs) → Chain 48 sR ((s54T nds).eb (2 * i)) xs → Wds s aMK 6144 (fun _ => 0) →
      out.length ≤ (s54T nds).cap i → UseI F done es out →
      (done ++ pairsP ((s54T nds).bt (2 * i)) l r xs ur).Nodup →
      AmtS s (useP c k x l r F ((pairsP ((s54T nds).bt (2 * i)) l r xs ur).take ((s54T nds).cap i - out.length)) es out)
        (130 * xs.length + 28 * wlS F xs + cE54 * ((s54T nds).cap i - out.length) + 2) fun t y _ m =>
        t.pc = ad MB 217 ∧ UV nds i rd F nx sR t y.1 y.2 ∧ Wds t aMK 6144 (fun _ => 0) ∧
        UseI F (done ++ (pairsP ((s54T nds).bt (2 * i)) l r xs ur).take ((s54T nds).cap i - out.length)) y.1 y.2 ∧
        y.1.length = es.length + m := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hV : VM_LO = 0xf80000 := rfl
  have hVH : VM_HI = 0xfc0000 := rfl
  have hEH : S54_ENT_HI = 0x58c000 := rfl
  have hTH : S54_TAB_HI = 0xddf000 := rfl
  have hTL : S54_TAB_LO = 0x5b8000 := rfl
  have q1 : aMK = 0x124000 := rfl
  have hF : (s54T nds).F = 0xfffca0 := rfl
  have i2 := G.i2
  have i4 := G.i4
  have nd : (s54T nds).Nd i := ⟨i2, by change i < 2 * 412; omega⟩
  have nl : (s54T nds).Nd (2 * i) := ⟨by omega, by change 2 * i < 2 * 412; omega⟩
  have nr : (s54T nds).Nd (2 * i + 1) := ⟨by omega, by change 2 * i + 1 < 2 * 412; omega⟩
  obtain ⟨-, el8, el0, elB⟩ := s54_eb_ok nds nl
  obtain ⟨-, ur8, ur0, urB⟩ := s54_ub_ok nds nr
  obtain ⟨m1, ma, -, m20, -⟩ := s54_mod_ok nds nr
  have btr : (s54T nds).bt (2 * i + 1) = s54Mod (2 * i + 1) := rfl
  have bq : (s54T nds).bt (2 * i + 1) = (s54T nds).bt (2 * i) := jm_btc nds (by omega) i4 (by omega)
  have rml := (s54_room_le nds nl).1
  have rmr := (s54_room_le nds nr).1
  have rmi : (s54T nds).room i = 2 * (s54T nds).cap i := if_pos (show i < 412 by omega)
  have cpi := (s54_room_le nds nd).1
  have rl := G.rl
  have rr := G.rr
  have rl6 := (s54_room_le nds nl).2.2.1 (by omega)
  have rr6 := (s54_room_le nds nr).2.2.1 (by omega)
  have fc := G.fc
  intro xs
  induction xs with
  | nil =>
    intro s es out done _ hpc hU r27 _ hW hn hI _
    obtain ⟨s1, B1⟩ := ju_bE4 s hpc
    rw [r27, if_pos (show BitVec.ofNat 64 (hd1 []) = 0#64 from rfl)] at B1
    rw [show pairsP ((s54T nds).bt (2 * i)) l r [] ur = [] from rfl, List.take_nil, useP, List.append_nil]
    refine (AmtS.steps (k1 := 1) (K := 0) B1.run le_rfl (AmtS.pure ?_)).mono (by omega) fun _ _ _ _ _ h => h
    exact ⟨B1.pc, hU.blk i2 i4 (ju_ru B1.regs) (B1.regs _ (by decide)) (B1.regs _ (by decide)) B1.mem,
      fun j hj => (B1.mem _).trans (hW j hj), hI, rfl⟩
  | cons x0 xs ih =>
    intro s es out done hxs hpc hU r27 hC hW hn hI hnd
    have hx : x0 < l.es.length := hxs x0 List.mem_cons_self
    have ho : out.length ≤ 11264 := by omega
    -- ms 164
    obtain ⟨s1, B1⟩ := ju_bE4 s hpc
    rw [r27, if_neg (by
      simp only [hd1]; intro h; have := congrArg BitVec.toNat h; rw [tnat (by omega)] at this; simp at this)] at B1
    have U1 := hU.blk i2 i4 (ju_ru B1.regs) (B1.regs _ (by decide)) (B1.regs _ (by decide)) B1.mem
    -- ms 165
    obtain ⟨s2, B2, x14⟩ := ju_bF s1 B1.pc
    have U2 := U1.blk i2 i4 (ju_ru B2.regs) (B2.regs _ (by decide)) (B2.regs _ (by decide)) B2.mem
    have r27b : s2.getReg .x27 = BitVec.ofNat 64 (x0 + 1) := by rw [B2.regs _ (by decide), B1.regs _ (by decide), r27]; rfl
    -- ms 166: the marks of `x0`
    obtain ⟨s3, n3, c3, hn3, run3, pc3, rg3, o3, W3⟩ := ju_mark (k := 166) (w := 0x4e4000ef#32) (off := 1252#21)
      (by decide) (by decide) rfl (by decide) B2.pc U2.env i2 i4 U2.at_.1 r27b x14 (Or.inr rfl) (by omega : x0 < nx)
      (by omega) U2.hl (ju_ents_pre U2.node.ents hI.pre).lws (by omega) (by omega) G.fnd
      (fun e he => by have := G.fri e he; omega) (g := fun _ => 0)
      (fun j hj => (B2.mem _).trans ((B1.mem _).trans (hW j hj))) (fun _ _ _ => rfl)
    have W3' : Wds s3 aMK 6144 (mark F x0) := fun j hj => by rw [W3 j hj]; simp
    have o3n : ∀ a : Nat, a < MEMORY_BYTES → (a < 0xfffca0 + 120 ∨ 0xfffca0 + 128 ≤ a) → ¬ (0x124000 ≤ a ∧ a < 0x130000) →
        s3.getMem (BitVec.ofNat 64 a) = s2.getMem (BitVec.ofNat 64 a) := fun a ha h1 h2 => o3 _ (by
      intro rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
      rw [tn ha.le]; rcases hrg with rfl | rfl <;> dsimp only <;> omega)
    have U3 := U2.mkw i2 i4 (ju_ru rg3) (rg3 _ (by decide)) (rg3 _ (by decide))
      (fun a ha hS hK => o3n a ha (by unfold Scr at hS; rw [hF] at hS; omega) hK)
      ((o3n 0x1008 (by omega) (by omega) (by omega)).trans U2.env.z8)
      ((o3n 0x1030 (by omega) (by omega) (by omega)).trans U2.env.z48)
      ((o3n 0x1038 (by omega) (by omega) (by omega)).trans U2.env.z56)
      (wr_rng o3 fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> dsimp only <;> omega)
    -- ms 167
    obtain ⟨s4, B4, x10g⟩ := ju_bG s3 pc3
    rw [rg3 _ (by decide), r27b, sub1 x0 (by omega)] at x10g
    have U4 := U3.blk i2 i4 (ju_ru B4.regs) (B4.regs _ (by decide)) (B4.regs _ (by decide)) B4.mem
    -- ms 168
    obtain ⟨s5, run5, pc5, a10, a11, rg5, m5⟩ := ju_kids (k := 168) (w := 0x368000ef#32) (off := 872#21) (by decide)
      (by decide) rfl (by decide) B4.pc U4.env i2 i4 U4.at_.1 x10g (ju_ofn _)
    have U5 := U4.blk i2 i4 (ju_ru rg5) (rg5 _ (by decide)) (rg5 _ (by decide)) m5
    -- ms 169–174: the residue of `x0`
    have EL := ents_own54 nl rl (fun a ha => U5.kid i2 i4 (Or.inl rfl) ha) G.el
    obtain ⟨VL, -⟩ := EL x0 hx
    obtain ⟨s6, n6, c6, hn6, run6, pc6, x30r, rg6, m6⟩ := ju_resB pc5 U5.env i2 i4 U5.at_.1 a10 (by omega) (by omega) VL
    have U6 := U5.blk i2 i4 (ju_ru rg6) (rg6 _ (by decide)) (rg6 _ (by decide)) m6
    -- ms 175–176
    obtain ⟨s7, B7, x28j⟩ := ju_bJ s6 pc6
    rw [U6.at_.1.1, show (1#64 : Word).toNat % 64 = 1 from rfl, lz_shl1 i (by omega), add_nat] at x28j
    have U7 := U6.blk i2 i4 (ju_ru B7.regs) (B7.regs _ (by decide)) (B7.regs _ (by decide)) B7.mem
    -- ms 177: `ms_ub_head` of `2 i + 1`
    obtain ⟨ub, ok1, ok2⟩ := ju_ub (e := 1) U7.env i2 i4 (by omega) U7.at_.1.2 x28j
    obtain ⟨s8, run8, pc8, x5e, rg8, m8⟩ := callHead (k := 177) (w := 0x31c000ef#32) (off := 0x31c#21) (by decide)
      (by decide) rfl (by decide) s7 B7.pc ok1 ok2
    rw [ub] at x5e
    have U8 := U7.blk i2 i4 (ju_ru rg8) (rg8 _ (by decide)) (rg8 _ (by decide)) m8
    -- ms 178–180: the head of the bucket
    set v := (l.es.getD x0 default).v with hv
    set res := v.toNat % (s54T nds).bt (2 * i + 1) with hres
    have rlt : res < (s54T nds).bt (2 * i + 1) := Nat.mod_lt _ (by omega)
    have x30e : s8.getReg .x30 = BitVec.ofNat 64 (8 * res) := by rw [rg8 _ (by decide), B7.regs _ (by decide), x30r]
    have bA : s8.getReg .x5 + s8.getReg .x30 = BitVec.ofNat 64 ((s54T nds).ub (2 * i + 1) + 8 * res) := by
      rw [x5e, x30e, add_nat]
    obtain ⟨s9, run9, pc9, rg9, m9⟩ := ju_bK s8 pc8 (by rw [ju_spv U8.env]; exact ju_okS 112 (by omega) (by omega))
      (by rw [bA, tn (by omega)]; omega) (by rw [bA]; exact ok_sub_lo (by omega) (by omega))
    set ys := inResidue ((s54T nds).bt (2 * i + 1)) r.es ur res with hys
    have B0 := G.bk res rlt
    rw [← hys] at B0
    have ysL : ∀ y ∈ ys, y < r.es.length := fun y hy => G.urr y (List.mem_filter.1 hy).1
    have h1 := hd1_lt ysL
    have h2 := hd1_rev_lt ysL
    have ownB : S54Own (s54T nds) (2 * i + 1) ((s54T nds).ub (2 * i + 1) + 8 * res) :=
      Or.inr ⟨nr, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
    rw [ju_spv U8.env, bA, U8.kid i2 i4 (Or.inr rfl) ownB, B0.1, wu_lo (by omega) (by omega)] at m9
    have U9 := U8.scrw i2 i4 (ju_ru rg9) (rg9 _ (by decide)) (rg9 _ (by decide)) (by omega) (by omega) m9
    have r27_9 : s9.getReg .x27 = BitVec.ofNat 64 (x0 + 1) := by
      rw [rg9 _ (by decide), rg8 _ (by decide), B7.regs _ (by decide), rg6 _ (by decide), rg5 _ (by decide),
        B4.regs _ (by decide), rg3 _ (by decide), r27b]
    have W9 : Wds s9 aMK 6144 (mark F x0) := fun j hj => by
      rw [m9, if_neg (ne' (by omega) (by omega) (by omega)), m8, B7.mem, m6, m5, B4.mem]; exact W3' j hj
    have pe : pairsP ((s54T nds).bt (2 * i)) l r (x0 :: xs) ur =
        (ys.map fun y => (x0, y)) ++ pairsP ((s54T nds).bt (2 * i)) l r xs ur := by
      rw [pairs_cons, filt_res, ← bq]; rfl
    rw [pe] at hnd ⊢
    have Y := ju_y plain G hq hx ys (s := s9) (es := es) (out := out) (done := done) ysL pc9 U9 r27_9
      (by rw [m9, if_pos rfl]) B0.2 W9 hn hI (hnd.sublist (by rw [← List.append_assoc]; exact List.sublist_append_left _ _))
    rw [take_pairs, useP_append, List.map_take]
    set A := (ys.map fun y => (x0, y)).take ((s54T nds).cap i - out.length) with hA
    have Al : A.length = min ((s54T nds).cap i - out.length) ys.length := by rw [hA, List.length_take, List.length_map]
    have ws : wlS F (x0 :: xs) = (withL F x0).length + wlS F xs := by simp [wlS]
    have run9' := ((((((((B1.run.trans B2.run).trans run3).trans B4.run).trans run5).trans run6).trans B7.run).trans
      run8).trans run9)
    refine (AmtS.steps (k1 := 1 + 1 + (14 * (withL F x0).length + 17) + 1 + 12 + 22 + 2 + 6 + 3)
      (K := cE54 * min ys.length ((s54T nds).cap i - out.length) + 10 + (14 * (withL F x0).length + 39 +
        (130 * xs.length + 28 * wlS F xs + cE54 * ((s54T nds).cap i - out.length - A.length) + 2)))
      run9' (by omega) (AmtS.bind Y (by omega) ?_)).mono ?_ fun _ _ _ _ _ h => h
    swap
    · rw [ws, List.length_cons, Al]; simp only [cE54]
      have : min ys.length ((s54T nds).cap i - out.length) = min ((s54T nds).cap i - out.length) ys.length := Nat.min_comm _ _
      rw [this]
      have e2 : 300 * min ((s54T nds).cap i - out.length) ys.length +
          300 * ((s54T nds).cap i - out.length - min ((s54T nds).cap i - out.length) ys.length) =
          300 * ((s54T nds).cap i - out.length) := by rw [← Nat.mul_add]; congr 1; omega
      omega
    rintro sC ⟨es', out'⟩ kC mC hkC ⟨pC, UC, vC, WC, IC, LC⟩
    dsimp only at UC IC LC vC ⊢
    simp only [cE54] at hkC ⊢
    have ol : out'.length = out.length + A.length := by rw [IC.len, List.length_append, hI.len]
    have Ale : A.length ≤ (s54T nds).cap i - out.length := by omega
    have ho' : out'.length ≤ 11264 := by omega
    -- ms 209
    obtain ⟨sD, BD, x14D⟩ := ju_bS sC pC
    have UD := UC.blk i2 i4 (ju_ru BD.regs) (BD.regs _ (by decide)) (BD.regs _ (by decide)) BD.mem
    -- ms 210: clear the marks of `x0`
    obtain ⟨sE, nE, cE, hnE, runE, pcE, rgE, oE, WE⟩ := ju_mark (k := 210) (w := 0x434000ef#32) (off := 1076#21)
      (by decide) (by decide) rfl (by decide) BD.pc UD.env i2 i4 UD.at_.1 ((BD.regs _ (by decide)).trans vC) x14D
      (Or.inl rfl) (by omega : x0 < nx) (by omega) UD.hl (ju_ents_pre UD.node.ents IC.pre).lws (by omega) (by omega)
      G.fnd (fun e he => by have := G.fri e he; omega) (g := mark F x0)
      (fun j hj => (BD.mem _).trans (WC j hj)) (fun _ _ h => h)
    have WE' : Wds sE aMK 6144 (fun _ => 0) := fun j hj => by rw [WE j hj]; simp
    have oEn : ∀ a : Nat, a < MEMORY_BYTES → (a < 0xfffca0 + 120 ∨ 0xfffca0 + 128 ≤ a) → ¬ (0x124000 ≤ a ∧ a < 0x130000) →
        sE.getMem (BitVec.ofNat 64 a) = sD.getMem (BitVec.ofNat 64 a) := fun a ha h1 h2 => oE _ (by
      intro rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
      rw [tn ha.le]; rcases hrg with rfl | rfl <;> dsimp only <;> omega)
    have UE := UD.mkw i2 i4 (ju_ru rgE) (rgE _ (by decide)) (rgE _ (by decide))
      (fun a ha hS hK => oEn a ha (by unfold Scr at hS; rw [hF] at hS; omega) hK)
      ((oEn 0x1008 (by omega) (by omega) (by omega)).trans UD.env.z8)
      ((oEn 0x1030 (by omega) (by omega) (by omega)).trans UD.env.z48)
      ((oEn 0x1038 (by omega) (by omega) (by omega)).trans UD.env.z56)
      (wr_rng oE fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> dsimp only <;> omega)
    -- ms 211
    obtain ⟨sF, nF, hnF, runF, pcF, x5F, rgF, mF⟩ := ju_cap (k := 211) (w := 0x24c000ef#32) (off := 588#21) (by decide)
      (by decide) rfl (by decide) pcE UE.env (by omega) i4 UE.at_.1
    have UF := UE.blk i2 i4 (ju_ru rgF) (rgF _ (by decide)) (rgF _ (by decide)) mF
    -- ms 212
    obtain ⟨sG, BG⟩ := ju_bT sF pcF
    rw [UF.s10, x5F] at BG
    have UG := UF.blk i2 i4 (ju_ru BG.regs) (BG.regs _ (by decide)) (BG.regs _ (by decide)) BG.mem
    have WG : Wds sG aMK 6144 (fun _ => 0) := fun j hj => by rw [BG.mem, mF]; exact WE' j hj
    have vG : sG.getReg .x27 = BitVec.ofNat 64 (x0 + 1) := by
      rw [BG.regs _ (by decide), rgF _ (by decide), rgE _ (by decide), BD.regs _ (by decide), vC]
    have runG := ((BD.run.trans runE).trans runF).trans BG.run
    by_cases full : out'.length = (s54T nds).cap i
    · rw [if_pos (by rw [full])] at BG
      have z0 : (s54T nds).cap i - out.length - ys.length = 0 := by omega
      rw [z0, List.take_zero, useP]
      refine (AmtS.steps (k1 := 1 + (14 * (withL F x0).length + 17) + 5 + 1) (K := 0) runG (by omega)
        (AmtS.pure ?_)).mono (by omega) fun _ _ _ _ _ h => h
      exact ⟨BG.pc, UG, WG, by rw [List.append_nil]; exact IC, by omega⟩
    rw [if_neg (fun e => full ((ofNat_inj (by omega) (by omega)).1 e))] at BG
    have Aeq : A = ys.map fun y => (x0, y) := by
      rw [hA]; exact List.take_of_length_le (by rw [List.length_map]; omega)
    have Al' : A.length = ys.length := by rw [Aeq, List.length_map]
    -- ms 213
    obtain ⟨sH, BH, x10H⟩ := ju_bU sG BG.pc
    rw [vG, sub1 x0 (by omega)] at x10H
    have UH := UG.blk i2 i4 (ju_ru BH.regs) (BH.regs _ (by decide)) (BH.regs _ (by decide)) BH.mem
    -- ms 214
    obtain ⟨sI, runI, pcI, a10I, a11I, rgI, mI⟩ := ju_kids (k := 214) (w := 0x2b0000ef#32) (off := 688#21) (by decide)
      (by decide) rfl (by decide) BH.pc UH.env i2 i4 UH.at_.1 x10H (ju_ofn _)
    have UI := UH.blk i2 i4 (ju_ru rgI) (rgI _ (by decide)) (rgI _ (by decide)) mI
    -- ms 215–216: the next left entry
    obtain ⟨sJ, BJ, x27J⟩ := ju_bV sI pcI (by rw [a10I, tn (by omega)]; omega)
      (by rw [a10I, ad8]; exact ok_sub_lo (by omega) (by omega))
    have own16 : S54Own (s54T nds) (2 * i) ((s54T nds).eb (2 * i) + 24 * x0 + 16) := Or.inr ⟨nl, Or.inl ⟨by omega, by omega⟩⟩
    have x27v : sJ.getReg .x27 = BitVec.ofNat 64 (hd1 xs) := by
      rw [x27J, a10I, ad8, ju_hu48, ← hC.1]; unfold fld Sr.lw; rw [UI.kid i2 i4 (Or.inl rfl) own16]
    have UJ := UI.blk i2 i4 (ju_ru BJ.regs) (BJ.regs _ (by decide)) (BJ.regs _ (by decide)) BJ.mem
    have IH := ih (s := sJ) (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) BJ.pc UJ x27v hC.2
      (fun j hj => by rw [BJ.mem, mI, BH.mem]; exact WG j hj) (by omega) IC (by rw [Aeq, List.append_assoc]; exact hnd)
    rw [ol, Al', ← Nat.sub_sub] at IH
    refine (AmtS.steps (k1 := 1 + (14 * (withL F x0).length + 17) + 5 + 1 + 1 + 12 + 2)
      (K := 130 * xs.length + 28 * wlS F xs + cE54 * ((s54T nds).cap i - out.length - ys.length) + 2)
      (((runG.trans BH.run).trans runI).trans BJ.run) (by omega) (IH.mono le_rfl ?_)).mono ?_ fun _ _ _ _ _ h => h
    · rintro t' z k' m' hk' ⟨w1, w2, w3, w4, w5⟩
      exact ⟨w1, w2, w3, by rw [List.append_assoc] at w4; exact w4, by omega⟩
    · rw [Al']; simp only [cE54]; omega

-- (JG1)


/-! # Join: the use phase from ms 131 to ms 217 -/

theorem ju_chainF {s t : MachineState} {eb n : Nat} (h : SameF 48 s t eb n) :
    ∀ {L : List Nat}, (∀ j ∈ L, j < n) → Chain 48 s eb L → Chain 48 t eb L
  | [], _, _ => trivial
  | j :: L, hL, ⟨e, c⟩ => ⟨(h j (hL j List.mem_cons_self)).trans e,
      ju_chainF h (fun k hk => hL k (List.mem_cons_of_mem _ hk)) c⟩

theorem ju_tail_mono {m m' u u' z : Nat} (hm : m ≤ m') (hu : u ≤ u') : tail54 m u z ≤ tail54 m' u' z := by
  unfold tail54
  have h1 : Nat.clog 2 m ≤ Nat.clog 2 m' := Nat.clog_mono_right 2 hm
  have h2 : Nat.clog 2 m * (16 * m + 21) ≤ Nat.clog 2 m' * (16 * m' + 21) := Nat.mul_le_mul h1 (by omega)
  omega

set_option maxHeartbeats 4000000 in
theorem ju_use {nds : List (List Node)} {c : Ctx} (plain : Signer.Plain c) {i rd nl nr k x : Nat} {l r : PSt}
    {ul ur : List Nat} {rdL rdR : Nat} {s0 u : MachineState} {F : List PEnt} {st : Nat} {q : List (Nat × Nat)}
    (hq : IsAsk (c.ask k x 0) ((s54T nds).hdJ i) (s54T nds).x2) (h1 : 2 ≤ i) (hi : i < 412)
    (hpc : u.pc = ad MB 131) (hA : AtS (s54T nds) u i F.length) (J : JM nds i rd nl nr l.es r.es s0 u F st q)
    (hDl : S54NodeD (s54T nds) s0 (2 * i) rdL l.es nl ul)
    (hDr : S54NodeD (s54T nds) s0 (2 * i + 1) rdR r.es nr ur) :
    AmtS u (useP c k x l r F ((pairsP ((s54T nds).bt (2 * i)) l r ul ur).take ((s54T nds).cap i)) F [])
      (3 * l.es.length + 11 * F.length + 40 + (130 * ul.length + 28 * F.length + cE54 * (s54T nds).cap i + 2))
      fun w y _ m => w.pc = ad MB 217 ∧ UV nds i rd F l.es.length u w y.1 y.2 ∧ Wds w aMK 6144 (fun _ => 0) ∧
        UseI F ((pairsP ((s54T nds).bt (2 * i)) l r ul ur).take ((s54T nds).cap i)) y.1 y.2 ∧ y.1.length = F.length + m := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hV : VM_LO = 0xf80000 := rfl
  have hEH : S54_ENT_HI = 0x58c000 := rfl
  have hTL : S54_TAB_LO = 0x5b8000 := rfl
  have hTH : S54_TAB_HI = 0xddf000 := rfl
  have q1 : aMK = 0x124000 := rfl
  have q0 : aHL = 0x118000 := rfl
  have q3 : aHN = 0x172000 := rfl
  have hs : ∀ j, Tab.sa j = 0x110000 + 32 * j := fun _ => rfl
  have nd : (s54T nds).Nd i := ⟨h1, by change i < 2 * 412; omega⟩
  have nl' : (s54T nds).Nd (2 * i) := ⟨by omega, by change 2 * i < 2 * 412; omega⟩
  have nr' : (s54T nds).Nd (2 * i + 1) := ⟨by omega, by change 2 * i + 1 < 2 * 412; omega⟩
  obtain ⟨-, ul8, ul0, ulB⟩ := s54_ub_ok nds nl'
  obtain ⟨-, ur8, ur0, urB⟩ := s54_ub_ok nds nr'
  obtain ⟨mo1, moa, -, -, -⟩ := s54_mod_ok nds nr'
  obtain ⟨ml1, mla, -, -, -⟩ := s54_mod_ok nds nl'
  have btr : (s54T nds).bt (2 * i + 1) = s54Mod (2 * i + 1) := rfl
  have rl6 := (s54_room_le nds nl').2.2.1 (by omega)
  have rr6 := (s54_room_le nds nr').2.2.1 (by omega)
  have rl := J.kv.rl
  have rr := J.kv.rr
  have rmi : (s54T nds).room i = 2 * (s54T nds).cap i := if_pos (show i < 412 by omega)
  have cpi := (s54_room_le nds nd).1
  have fc : F.length ≤ (s54T nds).cap i := J.mi.len
  have hrng : ∀ e ∈ F, e.li < nl ∧ e.ri < nr := fun e he => by
    have := J.mi.rng (ixs e) (List.mem_append_left _ (List.mem_map_of_mem he))
    unfold ixs at this; dsimp only at this; omega
  have nlX := J.nlX
  have nrY := J.nrY
  have fnd : (F.map ixs).Nodup := (List.nodup_append.1 J.mi.nodup).1
  -- the use buckets of the children, in `u`
  have uL := hDl.use
  have uR := hDr.use
  unfold S54UseB at uL uR
  rw [if_pos (by omega)] at uL
  rw [if_neg (by omega)] at uR
  have hub : u.getMem (BitVec.ofNat 64 ((s54T nds).ub (2 * i))) = BitVec.ofNat 64 (hd1 ul + 2 ^ 32 * hd1 ul.reverse) :=
    (J.kv.bl _ le_rfl (by have : 0 < s54Alloc (2 * i) := Nat.two_pow_pos _; omega)).trans uL.1
  have CL : Chain 48 u ((s54T nds).eb (2 * i)) ul := ju_chainF J.kv.ul hDl.lt uL.2
  have BR : S54Bkts 48 u ((s54T nds).ub (2 * i + 1)) ((s54T nds).eb (2 * i + 1)) ((s54T nds).bt (2 * i + 1)) r.es ur :=
    fun y hy => ⟨(J.kv.br _ (by omega) (by omega)).trans (uR y hy).1,
      ju_chainF J.kv.ur (fun j hj => hDr.lt j (List.mem_filter.1 hj).1) (uR y hy).2⟩
  have h1u := hd1_lt hDl.lt
  have h2u := hd1_rev_lt hDl.lt
  have hcnt : u.getMem (BitVec.ofNat 64 (Tab.sa (2 * i))) = BitVec.ofNat 64 l.es.length :=
    (J.kv.sw _ le_rfl (by omega)).trans hDl.cnt
  -- ms 131–163
  obtain ⟨t, n, cy, hn, run, pct, Et, At, x26, x27, Ht, fullt, rgt, frt, wrt⟩ := ju_pre hpc J.env h1 hi hA J.node hcnt (by omega)
    (fun e he => by have := hrng e he; omega) (by omega) hub (by omega) (by omega)
  have mR : ∀ a, a < MEMORY_BYTES → ¬ (0x118000 ≤ a ∧ a < 0x190000) → ¬ S54Own (s54T nds) i a →
      t.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a) := fun a ha n2 n3 =>
    frt a ha (fun h => n3 (Or.inl ⟨by omega, by omega⟩)) (by omega) (by omega)
  have U : UV nds i rd F l.es.length u t F [] := by
    refine ⟨Et, At, J.node.frameW nd (fun a ho hn => ?_) , fullt, fun j hj => absurd hj (by simp), by rw [x26]; rfl, Ht,
      fun a ha _ n2 n3 => mR a ha n2 n3, rgt, by omega, by omega, by simp, wrt⟩
    have w := (s54_own_wrk nds (by omega) ho).1
    exact frt a (s54Own_scr nds (by omega) ho).2 (by omega) (by omega) (by omega)
  have Zt : Wds t aMK 6144 (fun _ => 0) := fun j hj =>
    (frt _ (by omega) (by rw [hs]; omega) (by omega) (by omega)).trans (J.mark j hj)
  have G : UK nds i l r F ur u := ⟨h1, hi, J.kv.el, J.kv.er, rl, rr, BR, hDr.lt, hDr.nodup,
    fun e he => by have := hrng e he; omega, fun e he => by have := hrng e he; omega, fnd, fc⟩
  have X := ju_x plain G hq rfl ul (s := t) (es := F) (out := []) (done := []) hDl.lt pct U x27 CL Zt (Nat.zero_le _)
    (UseI.init fnd) (by rw [List.nil_append]; exact nodup_pairsP hDl.nodup hDr.nodup)
  rw [List.length_nil, Nat.sub_zero, List.nil_append] at X
  refine AmtS.steps (k1 := 3 * l.es.length + 11 * F.length + 40) run (by omega) (X.mono ?_ fun _ _ _ _ _ h => h)
  have := wlS_le (F := F) hDl.nodup
  omega

-- (JG2)


/-! # Join: the whole join step (ms 100 to ms 249) -/

set_option maxHeartbeats 8000000 in
theorem s54_join_stmt : S54JoinStmt := by
  intro nds c i k x a l r nl nr ul ur es st q s plain hE hNd hi hq hpc hA hmk hN hst hW hI hDl hDr h1 h2 h3 h4 h5
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hs : ∀ j, Tab.sa j = 0x110000 + 32 * j := fun _ => rfl
  have i2 : 2 ≤ i := hNd.1
  have hcap := (s54_room_le nds hNd).1
  have rmi : (s54T nds).room i = 2 * (s54T nds).cap i := if_pos (show i < 412 by omega)
  have eL := hI.len
  have nl' : (s54T nds).Nd (2 * i) := ⟨by omega, by change 2 * i < 2 * 412; omega⟩
  have nr' : (s54T nds).Nd (2 * i + 1) := ⟨by omega, by change 2 * i + 1 < 2 * 412; omega⟩
  -- the invariant of the more loop at ms 100
  have K0 : JK nds i nl nr l.es r.es s s st :=
    ⟨fun _ _ _ => rfl, hDl.ents, hDr.ents,
      fun _ => ⟨hDl.cnt, hDl.room, by have := hDl.rdl; have := hDl.le; omega, hDl.ents, hDl.nx (by omega), hDl.bk (by omega)⟩,
      fun _ => ⟨hDr.cnt, hDr.room, by have := hDr.rdl; have := hDr.le; omega, hDr.ents, hDr.nx (by omega), hDr.bk (by omega)⟩,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, hDl.room, hDr.room, hDl.full, hDr.full⟩
  have J0 : JM nds i es.length nl nr l.es r.es s s es st q :=
    ⟨hE, hA, fun _ _ => rfl, MemEqOutside.refl _ _, fun _ _ _ _ _ => rfl, hmk, hN, hst, hW, hI, K0, hDl.le, hDr.le, h5⟩
  have J1 := jm_loop plain i2 hi hq ((s54T nds).cap i + nl + nr) es st q s J0 hpc (by omega)
  unfold nodeP
  refine (AmtS.bind J1 (by simp only [cE54, cH54, wJoin54]; omega) ?_).mono le_rfl fun _ _ _ _ _ h => h
  rintro u F k1 m1 hk1 ⟨⟨pu, Au, st', q', J⟩, hlen⟩
  have fc : F.length ≤ (s54T nds).cap i := J.mi.len
  have X := ju_use plain hq i2 hi pu Au J hDl hDr
  refine AmtS.bind X (by simp only [cE54, cH54, wJoin54] at hk1 ⊢; omega) ?_
  rintro w ⟨es', out⟩ k2 m2 hk2 ⟨pw, U, Zw, I, L⟩
  dsimp only at U I L ⊢
  have dl : ((pairsP ((s54T nds).bt (2 * i)) l r ul ur).take ((s54T nds).cap i)).length ≤ (s54T nds).cap i := by
    rw [List.length_take]; omega
  have ol := I.len
  have osz := I.size
  have hnd : out.Nodup := I.nodup ((nodup_pairsP hDl.nodup hDr.nodup).sublist (List.take_sublist _ _))
  have pl := I.pre.length_le
  obtain ⟨z, n, cz, hn, run, P⟩ := tail_spec54 (out := out) U.env hNd pw U.at_.1 Zw U.at_.2.2 U.s10 U.node U.full
    (by have := U.node.le; have := J.node.le; omega) pl U.arr (by omega) (fun j hj => I.lt hj) hnd
  have hK := ju_tail_mono (z := zw54 i) (show es'.length ≤ 2 * (s54T nds).cap i by omega) (show out.length ≤ (s54T nds).cap i by omega)
  refine (AmtS.steps (k1 := tail54 (2 * (s54T nds).cap i) ((s54T nds).cap i) (zw54 i)) (K := 0) run (by omega)
    (AmtS.pure ?_)).mono (by simp only [cE54, cH54, wJoin54] at hk1 hk2 ⊢; omega) fun _ _ _ _ _ h => h
  -- the post-condition
  have own2 : ∀ j, j = 2 * i ∨ j = 2 * i + 1 → ∀ b, S54Own (s54T nds) j b → z.getMem (BitVec.ofNat 64 b) = u.getMem (BitVec.ofNat 64 b) := by
    intro j hj b hb
    have nj : (s54T nds).Nd j := by rcases hj with rfl | rfl <;> assumption
    have := s54Own_range nds (by rcases hj with rfl | rfl <;> omega) hb
    have sc := s54Own_scr nds (by rcases hj with rfl | rfl <;> omega) hb
    have wk := s54_own_wrk nds (by rcases hj with rfl | rfl <;> omega) hb
    refine (P.chg b sc.2 sc.1 wk.1 wk.2 fun j' c1 c2 c3 ho => ?_).trans (U.kid i2 hi hj hb)
    subst c3
    exact absurd (s54T_sep nds j j' b (by rcases hj with rfl | rfl <;> omega) (by rcases hj with rfl | rfl <;> omega) (by omega) (by omega) hb ho) (by omega)
  have ents : ∀ j, j = 2 * i ∨ j = 2 * i + 1 → ∀ E : List PEnt, E.length ≤ (s54T nds).room j →
      EntsAt u ((s54T nds).eb j) E → EntsAt z ((s54T nds).eb j) E := fun j hj E hE he =>
    he.congr fun b b1 b2 => own2 j hj b (Or.inr ⟨by rcases hj with rfl | rfl <;> assumption, Or.inl ⟨b1, by omega⟩⟩)
  refine ⟨⟨P.env, (J.regs.trans U.regs (fun _ h => h) (by decide)).trans P.regs (fun _ h => h) (fun _ h => h),
      (J.mem.trans U.wr).trans P.mem, fun b b1 b2 b3 b4 b5 => ?_, P.pc, P.at_, P.mark, P.node⟩,
    ents _ (Or.inl rfl) _ J.kv.rl J.kv.el, ents _ (Or.inr rfl) _ J.kv.rr J.kv.er, by dsimp only; omega, by dsimp only; omega, ?_, by dsimp only; omega, by dsimp only; omega⟩
  · have nI : ¬ S54Own (s54T nds) i b := b5 i (by omega) (by change i < 2 * 412; omega) (Or.inl rfl)
    rw [P.chg b b1 b2 b3 b4 fun j c1 c2 c3 => b5 j c1 c2 (Or.inl c3),
      U.fr b b1 b2 (fun h => b3 (Or.inl h)) nI,
      J.same b b1 b2 b4 fun h => ?_]
    rcases h with h | h | h
    · exact nI h
    · exact b5 _ (by omega) (by change 2 * i < 2 * 412; omega) (Or.inr (Or.inl rfl)) h
    · exact b5 _ (by omega) (by change 2 * i + 1 < 2 * 412; omega) (Or.inr (Or.inr rfl)) h
  · dsimp only; exact (List.length_filter_le _ _).trans (by omega)


/-- **The search contract.** -/
theorem s54_ms_search_safe : S54MsSpec2 := s54_ms_search_safe_of_join s54_join_stmt

end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
end
