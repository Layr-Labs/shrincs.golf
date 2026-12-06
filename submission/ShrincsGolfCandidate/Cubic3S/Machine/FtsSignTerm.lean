import ShrincsGolfCandidate.Cubic3S.Wire
import ShrincsGolfCandidate.Cubic3S.Machine.RoDataOps
import ShrincsGolfCandidate.Cubic3S.Machine.RunChainInv
import ShrincsGolfCandidate.Cubic3S.Machine.FtsGuardOpt
import ShrincsGolfCandidate.Cubic3S.Machine.KeygenLeaf

/-!
# `Cubic3S` Sign `fts_sign_all` Terminal Row Refinement (`FtsSignTerm.lean`)

Provides:
1. Cost-bounded `SimRun` composition helpers (`simRun_bind_cost`, `simRun_steps_then_cost`,
   `simRun_then_steps_cost`), `MemEqOutside.mono`, and `cw3_byte_extract` / `w0Fts*_bv` helpers.
2. `ftsGuardOpt_cycles_spec` and `ftsGuardOpt_wire_spec` adding exact `c.cycles` bounds and
   `InStep1` / `InChain` preservation on top of `RunChainInv.runChain_spec_inv` and `SG_CODE_fts_guard_opt`.
3. Exact `SimRun` refinement of the terminal `SdT2` loop (`ftsSignTermWords`, `245` insns
   at `0x1b7c#64`..`0x1f4c#64`): `ftsTermRow_spec` matching `ftsTermRowM` (`48,640` blocks).
-/

namespace ShrincsGolfCandidate.Cubic3S.Machine.FtsSignTerm

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Lib.Rv
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Wire hiding mkQuery packWords unpackWord packWords_toNat unpackWord_packWords
open ShrincsGolfCandidate.Cubic3S.Machine.Images
open ShrincsGolfCandidate.Cubic3S.Machine.AutoLayout
open ShrincsGolfCandidate.Cubic3S.Machine.Base
open ShrincsGolfCandidate.Cubic3S.Machine.StepMem
open ShrincsGolfCandidate.Cubic3S.Machine.LeafOps
open ShrincsGolfCandidate.Cubic3S.Machine.RoDataOps
open ShrincsGolfCandidate.Cubic3S.Machine.RunChain
open ShrincsGolfCandidate.Cubic3S.Machine.RunChainInv
open ShrincsGolfCandidate.Cubic3S.Machine.FtsGuardOpt
open ShrincsGolfCandidate.Cubic3S.Machine.KeygenLeaf

/-! ============================================================================
    SECTION 1: General Frame, Cost, and BitVec Helpers
    ============================================================================ -/

theorem MemEqOutside.mono {r₁ r₂ : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside r₁ s t) (hsub : ∀ x ∈ r₁, ∃ y ∈ r₂, y.1 ≤ x.1 ∧ x.2 ≤ y.2) :
    MemEqOutside r₂ s t := fun a ha => h a fun x hx => by
  obtain ⟨y, hy, hy1, hy2⟩ := hsub x hx
  rcases ha y hy with hlt | hle
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem simRun_bind_cost {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ y₁ y₂ b₁ b₂ k₁ k₂ : Nat}
    {P₁ : MachineState → α → Prop} {Q : MachineState → β → Prop}
    (h₁ : SimRun image s ideal₁ m₁
      (fun t a c => P₁ t a ∧ c.steps ≤ m₁ ∧ c.cycles ≤ y₁ ∧ c.blocks = b₁ ∧ c.calls = k₁))
    (h₂ : ∀ t a, P₁ t a →
      SimRun image t (ideal₂ a) m₂
        (fun u b c => Q u b ∧ c.steps ≤ m₂ ∧ c.cycles ≤ y₂ ∧ c.blocks = b₂ ∧ c.calls = k₂)) :
    SimRun image s (ideal₁ >>= ideal₂) (m₁ + m₂)
      (fun u b c => Q u b ∧ c.steps ≤ m₁ + m₂ ∧ c.cycles ≤ y₁ + y₂ ∧
        c.blocks = b₁ + b₂ ∧ c.calls = k₁ + k₂) :=
  (h₁.bind fun t a _ ⟨hp₁, _⟩ _ => h₂ t a hp₁).conseq (le_refl _) fun _ _ _
    ⟨_, _, _, _, ⟨_, hs1, hy1, hb1, hk1⟩, _, ⟨hq, hs2, hy2, hb2, hk2⟩, _, hc⟩ _ =>
    ⟨hq,
      by rw [hc]; simp [ExecCost.add]; omega,
      by rw [hc]; simp [ExecCost.add]; omega,
      by rw [hc]; simp [ExecCost.add, hb1, hb2],
      by rw [hc]; simp [ExecCost.add, hk1, hk2]⟩

theorem simRun_steps_then_cost {image : Image} {s t : MachineState} {k cyc : Nat}
    {α : Type} {ideal : OracleComp HashSpec α} {m y b k' : Nat}
    {P : MachineState → α → Prop}
    (hs : Steps image s k cyc t)
    (hr : SimRun image t ideal m
      (fun u a c => P u a ∧ c.steps ≤ m ∧ c.cycles ≤ y ∧ c.blocks = b ∧ c.calls = k')) :
    SimRun image s ideal (k + m)
      (fun u a c => P u a ∧ c.steps ≤ k + m ∧ c.cycles ≤ cyc + y ∧ c.blocks = b ∧ c.calls = k') := by
  refine (SimRun.steps_then hs hr).conseq (le_refl _) ?_
  rintro u a c ⟨c', ⟨hp, hs', hy', hb', hk'⟩, _, rfl⟩ _
  exact ⟨hp, by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega,
    by simp [ExecCost.add, hb'], by simp [ExecCost.add, hk']⟩

theorem simRun_then_steps_cost {image : Image} {s : MachineState}
    {α : Type} {ideal : OracleComp HashSpec α} {m y b k' k cyc : Nat}
    {P : MachineState → α → Prop} {f : MachineState → MachineState}
    (hr : SimRun image s ideal m
      (fun t a c => P t a ∧ c.steps ≤ m ∧ c.cycles ≤ y ∧ c.blocks = b ∧ c.calls = k'))
    (hs : ∀ t a, P t a → Steps image t k cyc (f t)) :
    SimRun image s ideal (m + k)
      (fun u a c => ∃ t, P t a ∧ u = f t ∧ c.steps ≤ m + k ∧ c.cycles ≤ y + cyc ∧
        c.blocks = b ∧ c.calls = k') := by
  refine (hr.then_steps fun t a c ⟨hp, _⟩ _ => hs t a hp).conseq (le_refl _) ?_
  rintro u a c ⟨t, c', ⟨hp, hs', hy', hb', hk'⟩, _, rfl, rfl⟩ _
  exact ⟨t, hp, rfl, by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega,
    by simp [ExecCost.add, hb'], by simp [ExecCost.add, hk']⟩

theorem bv_shr_ofNat {x k : Nat} (hx : x < 2 ^ 64) :
    (BitVec.ofNat 64 x >>> k) = BitVec.ofNat 64 (x / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hx, Nat.shiftRight_eq_div_pow,
    bv_ofNat_toNat_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]

theorem bv_and_mask_ofNat {x k : Nat} (hx : x < 2 ^ 64) {mask : Word}
    (hmask : mask = BitVec.ofNat 64 (2 ^ k - 1)) (hk : k ≤ 64) :
    BitVec.ofNat 64 x &&& mask = BitVec.ofNat 64 (x % 2 ^ k) := by
  subst hmask
  have hpow : 2 ^ k - 1 < 2 ^ 64 := by
    have : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hpow,
    Nat.and_two_pow_sub_one_eq_mod, bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.mod_le _ _) hx)]

theorem packCw3_zeroExtend (cw : Cw3) (h0 : cw 0 ≤ 12) (h1 : cw 1 ≤ 12) (h2 : cw 2 ≤ 12) :
    (packCw3 cw).zeroExtend 64 = BitVec.ofNat 64 (cw 0 + cw 1 * 2 ^ 8 + cw 2 * 2 ^ 16) := by
  have hlt32 : cw 0 + cw 1 * 2 ^ 8 + cw 2 * 2 ^ 16 < 2 ^ 32 := by omega
  apply BitVec.eq_of_toNat_eq
  unfold packCw3
  change (BitVec.setWidth 64 _).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32,
    Nat.mod_eq_of_lt (by omega)]

theorem cw3_byte_extract (cw : Cw3) (h0 : cw 0 ≤ 12) (h1 : cw 1 ≤ 12) (h2 : cw 2 ≤ 12)
    (j : Nat) (hj : j < 3) :
    ((BitVec.ofNat 64 (cw 0 + cw 1 * 2 ^ 8 + cw 2 * 2 ^ 16)) >>>
      ((BitVec.ofNat 64 j <<< 3).toNat % 64)) &&& 0xff#64 =
    BitVec.ofNat 64 (cw ⟨j, hj⟩) := by
  have hlt0 : cw 0 + cw 1 * 2 ^ 8 + cw 2 * 2 ^ 16 < 2 ^ 64 := by omega
  have hp8 : (2 : Nat) ^ 8 = 256 := rfl
  have hp16 : (2 : Nat) ^ 16 = 65536 := rfl
  rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl | rfl | rfl
  · change (BitVec.ofNat 64 _ >>> 0) &&& 0xff#64 = _
    rw [bv_shr_ofNat hlt0, Nat.pow_zero, Nat.div_one,
      bv_and_mask_ofNat hlt0 (k := 8) (show (0xff#64 : Word) = BitVec.ofNat 64 (2 ^ 8 - 1) from rfl) (by decide)]
    congr 1; rw [show (⟨0, hj⟩ : Fin 3) = 0 from rfl]; simp only [hp8, hp16]; omega
  · change (BitVec.ofNat 64 _ >>> 8) &&& 0xff#64 = _
    have hlt1 : (cw 0 + cw 1 * 2 ^ 8 + cw 2 * 2 ^ 16) / 2 ^ 8 < 2 ^ 64 :=
      lt_of_le_of_lt (Nat.div_le_self _ _) hlt0
    rw [bv_shr_ofNat hlt0,
      bv_and_mask_ofNat hlt1 (k := 8) (show (0xff#64 : Word) = BitVec.ofNat 64 (2 ^ 8 - 1) from rfl) (by decide)]
    congr 1; rw [show (⟨1, hj⟩ : Fin 3) = 1 from rfl]; simp only [hp8, hp16]; omega
  · change (BitVec.ofNat 64 _ >>> 16) &&& 0xff#64 = _
    have hlt2 : (cw 0 + cw 1 * 2 ^ 8 + cw 2 * 2 ^ 16) / 2 ^ 16 < 2 ^ 64 :=
      lt_of_le_of_lt (Nat.div_le_self _ _) hlt0
    rw [bv_shr_ofNat hlt0,
      bv_and_mask_ofNat hlt2 (k := 8) (show (0xff#64 : Word) = BitVec.ofNat 64 (2 ^ 8 - 1) from rfl) (by decide)]
    congr 1; rw [show (⟨2, hj⟩ : Fin 3) = 2 from rfl]; simp only [hp8, hp16]; omega

theorem nodeHiBit_lt (x : Node) : nodeHiBit x < 2 := by
  unfold nodeHiBit; split_ifs <;> omega

def w0FtsGuard (s j who idx : Nat) : Nat :=
  TAG_FTS_GUARD + s * 2 ^ 8 + j * 2 ^ 13 + who * 2 ^ 16 + idx * 2 ^ 26

def w0FtsNode (s j who pidx : Nat) : Nat :=
  TAG_FTS_NODE + s * 2 ^ 8 + j * 2 ^ 13 + who * 2 ^ 24 + pidx * 2 ^ 36

theorem w0FtsGuard_bv (s j who idx : Nat)
    (hs : s < 32) (hj : j < 8) (hwho : who < 512) (hidx : idx < 8) :
    (((((BitVec.ofNat 64 TAG_FTS_GUARD) ||| (BitVec.ofNat 64 s <<< 8)) |||
      (BitVec.ofNat 64 j <<< 13)) ||| (BitVec.ofNat 64 who <<< 16)) |||
      (BitVec.ofNat 64 idx <<< 26)) =
    BitVec.ofNat 64 (w0FtsGuard s j who idx) := by
  unfold w0FtsGuard
  have htag : TAG_FTS_GUARD = 3 := rfl
  have hp8 : (2 : Nat) ^ 8 = 256 := rfl
  have hp13 : (2 : Nat) ^ 13 = 8192 := rfl
  have hp16 : (2 : Nat) ^ 16 = 65536 := rfl
  have hp26 : (2 : Nat) ^ 26 = 67108864 := rfl
  have hp64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  simp only [htag]
  rw [bv_or_shift_eq_add (by decide) (by decide) (by omega)]
  rw [bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  rw [bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  rw [bv_or_shift_eq_add (by omega) (by decide) (by omega)]

theorem w0FtsNode_bv (s j who pidx : Nat)
    (hs : s < 32) (hj : j < 8) (hwho : who < 512) (hpidx : pidx < 4) :
    (((((BitVec.ofNat 64 TAG_FTS_NODE) ||| (BitVec.ofNat 64 s <<< 8)) |||
      (BitVec.ofNat 64 j <<< 13)) ||| (BitVec.ofNat 64 who <<< 24)) |||
      (BitVec.ofNat 64 pidx <<< 36)) =
    BitVec.ofNat 64 (w0FtsNode s j who pidx) := by
  unfold w0FtsNode
  have htag : TAG_FTS_NODE = 4 := rfl
  have hp8 : (2 : Nat) ^ 8 = 256 := rfl
  have hp13 : (2 : Nat) ^ 13 = 8192 := rfl
  have hp24 : (2 : Nat) ^ 24 = 16777216 := rfl
  have hp36 : (2 : Nat) ^ 36 = 68719476736 := rfl
  have hp64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  simp only [htag]
  rw [bv_or_shift_eq_add (by decide) (by decide) (by omega)]
  rw [bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  rw [bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  rw [bv_or_shift_eq_add (by omega) (by decide) (by omega)]

theorem w0FtsLeaf_bv (who leaf : Nat) (nd : Node)
    (hwho : who < 512) (hleaf : leaf < 4) :
    ((((BitVec.ofNat 64 TAG_FTS_LEAF) ||| (BitVec.ofNat 64 who <<< 8)) |||
      (BitVec.ofNat 64 leaf <<< 20)) ||| (BitVec.ofNat 64 (nodeHiBit nd) <<< 40)) =
    BitVec.ofNat 64 (TAG_FTS_LEAF + who * 2 ^ 8 + leaf * 2 ^ 20 + nodeHiBit nd * 2 ^ 40) := by
  have hb := nodeHiBit_lt nd
  have htag : TAG_FTS_LEAF = 5 := rfl
  have hp8 : (2 : Nat) ^ 8 = 256 := rfl
  have hp20 : (2 : Nat) ^ 20 = 1048576 := rfl
  have hp40 : (2 : Nat) ^ 40 = 1099511627776 := rfl
  have hp64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  simp only [htag]
  rw [bv_or_shift_eq_add (by decide) (by decide) (by omega)]
  rw [bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  rw [bv_or_shift_eq_add (by omega) (by decide) (by omega)]

theorem bv_xor_one_ofNat {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n ^^^ 1#64 = BitVec.ofNat 64 (n ^^^ 1) := by
  have hlt : n ^^^ 1 < 2 ^ 64 := Nat.xor_lt_two_pow hn (by decide : 1 < 2 ^ 64)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt hn, show (1#64 : Word).toNat = 1 from rfl,
    bv_ofNat_toNat_of_lt hlt]

theorem bv_ult_or_one_eq {a b c d : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 64) (hd : d < 2 ^ 64) :
    (if BitVec.ult ((BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 b) |||
        (BitVec.ofNat 64 c ^^^ BitVec.ofNat 64 d)) 1#64 then (1#64 : Word) else 0#64) =
    BitVec.ofNat 64 (if decide (a = b ∧ c = d) then 1 else 0) := by
  set u := BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 b
  set v := BitVec.ofNat 64 c ^^^ BitVec.ofNat 64 d
  have hor0 : (u ||| v = 0#64) ↔ (u = 0#64 ∧ v = 0#64) := by
    have hz : ∀ i : Nat, (0#64 : Word).getLsbD i = false := fun i => BitVec.getLsbD_zero
    constructor
    · intro h
      have hk : ∀ i : Nat, (u ||| v).getLsbD i = false := fun i => by rw [h]; exact hz i
      constructor
      · apply BitVec.eq_of_getLsbD_eq; intro i _
        have hbi := hk i; simp only [BitVec.getLsbD_or, Bool.or_eq_false_iff] at hbi
        rw [hbi.1, hz i]
      · apply BitVec.eq_of_getLsbD_eq; intro i _
        have hbi := hk i; simp only [BitVec.getLsbD_or, Bool.or_eq_false_iff] at hbi
        rw [hbi.2, hz i]
    · rintro ⟨hu, hv⟩; rw [hu, hv]; rfl
  have hxor0 : ∀ p q : Nat, p < 2 ^ 64 → q < 2 ^ 64 →
      ((BitVec.ofNat 64 p ^^^ BitVec.ofNat 64 q = 0#64) ↔ p = q) := by
    intro p q hp hq; constructor
    · intro h
      have h1 := congrArg (· ^^^ BitVec.ofNat 64 q) h
      simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] at h1
      have h2 := congrArg BitVec.toNat h1
      rwa [bv_ofNat_toNat_of_lt hp, bv_ofNat_toNat_of_lt hq] at h2
    · rintro rfl; exact @BitVec.xor_self 64 (BitVec.ofNat 64 p)
  have hu0v0 : ((u ||| v) = 0#64) ↔ (a = b ∧ c = d) := by
    rw [hor0, hxor0 a b ha hb, hxor0 c d hc hd]
  have hult : BitVec.ult (u ||| v) 1#64 = decide (a = b ∧ c = d) := by
    rw [BitVec.ult, show (1#64 : Word).toNat = 1 from rfl]
    by_cases he : a = b ∧ c = d
    · have hz := congrArg BitVec.toNat (hu0v0.mpr he)
      rw [show (0#64 : Word).toNat = 0 from rfl] at hz
      simp [hz, he]
    · have hnz : (u ||| v).toNat ≠ 0 := fun hz =>
        he (hu0v0.mp (BitVec.eq_of_toNat_eq hz))
      have hneg : decide ((u ||| v).toNat < 1) = false := decide_eq_false (by omega)
      exact hneg.trans (decide_eq_false he).symm
  rw [hult]
  by_cases he : a = b ∧ c = d <;> simp [he]

theorem bv_ult_nat_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.ult, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

def ebufAddr  (idx : Nat) : Word := BitVec.ofNat 64 (0x1400 + 32 * idx)
def rcurAddr  (idx : Nat) : Word := BitVec.ofNat 64 (0x8000 + 32 * idx)
def rnextAddr (idx : Nat) : Word := BitVec.ofNat 64 (0xC000 + 32 * idx)

def EbufSlotAt  (s : MachineState) (idx : Nat) (x : Node) : Prop := NodeAt s (ebufAddr idx) x
def RcurSlotAt  (s : MachineState) (idx : Nat) (x : Node) : Prop := NodeAt s (rcurAddr idx) x
def RnextSlotAt (s : MachineState) (idx : Nat) (x : Node) : Prop := NodeAt s (rnextAddr idx) x

theorem narrAddr_add_toNat (slot off : Nat) (hslot : slot < 180) (hoff : off ≤ 24) :
    (narrAddr slot + BitVec.ofNat 64 off).toNat = 0x2000 + 32 * slot + off := by
  unfold narrAddr
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem ebufAddr_add_toNat (idx off : Nat) (hidx : idx < 16) (hoff : off ≤ 24) :
    (ebufAddr idx + BitVec.ofNat 64 off).toNat = 0x1400 + 32 * idx + off := by
  unfold ebufAddr
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem rcurAddr_add_toNat (idx off : Nat) (hidx : idx < 512) (hoff : off ≤ 24) :
    (rcurAddr idx + BitVec.ofNat 64 off).toNat = 0x8000 + 32 * idx + off := by
  unfold rcurAddr
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem nodeAt_of_frame {s t : MachineState} {addr : Word} {x : Node} {rs : List (Nat × Nat)}
    (hn : NodeAt s addr x) (hm : MemEqOutside rs s t)
    (hd0 : ∀ rng ∈ rs, addr.toNat < rng.1 ∨ rng.2 ≤ addr.toNat)
    (hd8 : ∀ rng ∈ rs, (addr + 8#64).toNat < rng.1 ∨ rng.2 ≤ (addr + 8#64).toNat)
    (hd16 : ∀ rng ∈ rs, (addr + 16#64).toNat < rng.1 ∨ rng.2 ≤ (addr + 16#64).toNat) :
    NodeAt t addr x :=
  ⟨(hm _ hd0).trans hn.1, (hm _ hd8).trans hn.2.1, (hm _ hd16).trans hn.2.2⟩

theorem narrAt_of_narrSlotAt {s : MachineState} {slot : Nat} {x : Node}
    (h : NarrSlotAt s slot x) : NarrAt s slot x :=
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem narrSlotAt_of_frame {s t : MachineState} {slot : Nat} {x : Node} {rs : List (Nat × Nat)}
    (hs : NarrSlotAt s slot x) (hm : MemEqOutside rs s t)
    (hd : ∀ rng ∈ rs, 0x2000 + 32 * slot + 32 ≤ rng.1 ∨ rng.2 ≤ 0x2000 + 32 * slot)
    (hslot : slot < 180) :
    NarrSlotAt t slot x := by
  have hdisj : ∀ off ≤ 24, ∀ rng ∈ rs,
      (narrAddr slot + BitVec.ofNat 64 off).toNat < rng.1 ∨ rng.2 ≤ (narrAddr slot + BitVec.ofNat 64 off).toNat := by
    intro off hoff rng hr
    rw [narrAddr_add_toNat slot off hslot hoff]
    rcases hd rng hr with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hm _ (by simpa [BitVec.add_zero] using hdisj 0 (by decide))]; exact hs.1
  · rw [hm _ (hdisj 8 (by decide))]; exact hs.2.1
  · rw [hm _ (hdisj 16 (by decide))]; exact hs.2.2.1
  · rw [hm _ (hdisj 24 (by decide))]; exact hs.2.2.2

theorem ebufSlotAt_of_frame {s t : MachineState} {idx : Nat} {x : Node} {rs : List (Nat × Nat)}
    (hs : EbufSlotAt s idx x) (hm : MemEqOutside rs s t)
    (hd : ∀ rng ∈ rs, 0x1400 + 32 * idx + 32 ≤ rng.1 ∨ rng.2 ≤ 0x1400 + 32 * idx)
    (hidx : idx < 16) :
    EbufSlotAt t idx x := by
  have hdisj : ∀ off ≤ 24, ∀ rng ∈ rs,
      (ebufAddr idx + BitVec.ofNat 64 off).toNat < rng.1 ∨ rng.2 ≤ (ebufAddr idx + BitVec.ofNat 64 off).toNat := by
    intro off hoff rng hr
    rw [ebufAddr_add_toNat idx off hidx hoff]
    rcases hd rng hr with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  exact nodeAt_of_frame hs hm
    (by simpa [BitVec.add_zero] using hdisj 0 (by decide))
    (hdisj 8 (by decide)) (hdisj 16 (by decide))

theorem rcurSlotAt_of_frame {s t : MachineState} {idx : Nat} {x : Node} {rs : List (Nat × Nat)}
    (hs : RcurSlotAt s idx x) (hm : MemEqOutside rs s t)
    (hd : ∀ rng ∈ rs, 0x8000 + 32 * idx + 32 ≤ rng.1 ∨ rng.2 ≤ 0x8000 + 32 * idx)
    (hidx : idx < 512) :
    RcurSlotAt t idx x := by
  have hdisj : ∀ off ≤ 24, ∀ rng ∈ rs,
      (rcurAddr idx + BitVec.ofNat 64 off).toNat < rng.1 ∨ rng.2 ≤ (rcurAddr idx + BitVec.ofNat 64 off).toNat := by
    intro off hoff rng hr
    rw [rcurAddr_add_toNat idx off hidx hoff]
    rcases hd rng hr with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  exact nodeAt_of_frame hs hm
    (by simpa [BitVec.add_zero] using hdisj 0 (by decide))
    (hdisj 8 (by decide)) (hdisj 16 (by decide))

/-! ============================================================================
    SECTION 2: `fts_guard_opt` (`0x1a98#64`, `25` insns) Cycles + Wire Bridge
    ============================================================================ -/

private def fgoWords : List (BitVec 32) := [
  0x00069863#32, 0x00060693#32, 0x00000613#32, 0x919ff06f#32, 0xfd010113#32, 0x00113023#32, 0x00a13423#32, 0x00b13823#32,
  0x405603b3#32, 0x00713c23#32, 0x02513023#32, 0x02613423#32, 0x00000613#32, 0x00038693#32, 0x8edff0ef#32, 0x02813503#32,
  0xa0dff0ef#32, 0x00813503#32, 0x01013583#32, 0x01813603#32, 0x02013683#32, 0x8d1ff0ef#32, 0x00013083#32, 0x03010113#32,
  0x00008067#32
]

set_option maxRecDepth 200000 in
private theorem fgoWords_eq : fgoWords = SG_CODE_fts_guard_opt := by decide

private theorem codeAt_fgo : CodeAt signImage SG_PC_fts_guard_opt fgoWords := by
  rw [fgoWords_eq]; exact codeAt_SG_fts_guard_opt

private theorem fgo_code_sub {lo len : Nat} (hle : lo + len ≤ 25) :
    CodeAt signImage (BitVec.ofNat 64 (0x1a98 + 4 * lo)) ((fgoWords.drop lo).take len) := by
  have h := CodeAt.sub codeAt_fgo lo len (by simp [fgoWords]; omega)
  have hpc : SG_PC_fts_guard_opt + BitVec.ofNat 64 (4 * lo) = BitVec.ofNat 64 (0x1a98 + 4 * lo) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, show SG_PC_fts_guard_opt.toNat = 0x1a98 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  simpa [hpc] using h

private theorem fgo_jal_ra_at {lo : Nat} {w : BitVec 32} {off : BitVec 21}
    (hle : lo + 1 ≤ 25) (hw : (fgoWords.drop lo).take 1 = [w])
    (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1a98 + 4 * lo)) :
    Steps signImage s 1 1 ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hsub := fgo_code_sub (lo := lo) (len := 1) hle
  rw [hw] at hsub
  exact Steps.of_jal_ra (by rw [CodeAt.fetch_at hsub 0 w rfl s (by simpa [BitVec.add_zero] using hpc), hd])

private def fgoHeadBlk  : List (BitVec 32) := (fgoWords.drop 0).take 1
private def fgoNoSavBlk : List (BitVec 32) := (fgoWords.drop 1).take 3
private def fgoProBlk   : List (BitVec 32) := (fgoWords.drop 4).take 10
private def fgoLdSlot   : List (BitVec 32) := (fgoWords.drop 15).take 1
private def fgoLdTail   : List (BitVec 32) := (fgoWords.drop 17).take 4
private def fgoEpiBlk   : List (BitVec 32) := (fgoWords.drop 22).take 2

set_option maxRecDepth 100000 in shrincs_block fgoHeadSym  := symRun {} fgoHeadBlk  0x1a98#64 2
set_option maxRecDepth 100000 in shrincs_block fgoNoSavSym := symRun {} fgoNoSavBlk 0x1a9c#64 4
set_option maxRecDepth 100000 in shrincs_block fgoProSym   := symRun {} fgoProBlk   0x1aa8#64 12
set_option maxRecDepth 100000 in shrincs_block fgoLdSlotS  := symRun {} fgoLdSlot   0x1ad4#64 2
set_option maxRecDepth 100000 in shrincs_block fgoLdTailS  := symRun {} fgoLdTail   0x1adc#64 6
set_option maxRecDepth 100000 in shrincs_block fgoEpiSym   := symRun {} fgoEpiBlk   0x1af0#64 4

private def fgoInnerClob : List Reg := .x1 :: ftsGuardOptClob
private theorem fgoHeadPres0 : regFilePreserved [] fgoHeadSym.res.st.regs = true := rfl
private theorem fgoHeadPres  : regFilePreserved ftsGuardOptClob fgoHeadSym.res.st.regs  = true := rfl
private theorem fgoNoSavPres : regFilePreserved ftsGuardOptClob fgoNoSavSym.res.st.regs = true := rfl
private theorem fgoProPres   : regFilePreserved [.x2, .x7, .x12, .x13] fgoProSym.res.st.regs = true := rfl
private theorem fgoLdSlotP   : regFilePreserved fgoInnerClob fgoLdSlotS.res.st.regs = true := rfl
private theorem fgoLdTailP   : regFilePreserved fgoInnerClob fgoLdTailS.res.st.regs = true := rfl
private theorem fgoEpiPres   : regFilePreserved [.x1, .x2] fgoEpiSym.res.st.regs = true := rfl
private theorem fgoHeadNil   : fgoHeadSym.res.st.mem  = [] := rfl
private theorem fgoNoSavNil  : fgoNoSavSym.res.st.mem = [] := rfl
private theorem fgoLdSlotNil : fgoLdSlotS.res.st.mem  = [] := rfl
private theorem fgoLdTailNil : fgoLdTailS.res.st.mem  = [] := rfl
private theorem fgoEpiNil    : fgoEpiSym.res.st.mem   = [] := rfl

private theorem sp_add_neg (sp v : Word) (k : Nat)
    (hv : v.toNat = 2 ^ 64 - k) (_hsp_lo : 64 ≤ sp.toNat) (hk1 : 1 ≤ k) (hk64 : k ≤ 64) :
    sp + v = sp - BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, hv]; omega

private theorem sp_sub48_add_off (sp : Word) (off k : Nat)
    (_hsp_lo : 64 ≤ sp.toNat) (_hoff : off ≤ 48) (hk : k + off = 48) :
    (sp - 48#64) + BitVec.ofNat 64 off = sp - BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub,
    show (48#64 : Word).toNat = 48 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

private theorem sp_sub_add48 (sp : Word) (hsp_lo : 64 ≤ sp.toNat) :
    (sp - 48#64) + 48#64 = sp := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, show (48#64 : Word).toNat = 48 from rfl]
  have := sp.isLt; omega

private theorem inv_of_runChain {start steps thr : Nat} {x y : Node}
    (h0 : steps = 0 → y = x)
    (h1 : 0 < steps → if start + steps - 1 < thr then InStep1 y else InChain y) :
    (InStep1 x → InStep1 y) ∧ (thr = 0 → InChain x → InChain y) := by
  cases steps with
  | zero => exact ⟨fun hx => h0 rfl ▸ hx, fun _ hx => h0 rfl ▸ hx⟩
  | succ k =>
    have hpos := h1 (Nat.succ_pos k)
    refine ⟨?_, ?_⟩
    · intro _; split at hpos
      · exact hpos
      · exact inStep1_of_inChain hpos
    · intro hz _; subst hz
      simp only [Nat.not_lt_zero, ↓reduceIte] at hpos
      exact hpos

private theorem fgo_pro_steps
    (w0Base pos cap dVal narrSlot : Nat) (hd : dVal ≤ cap)
    (sp : Word) (hspLo : 0x10000 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO) (hspAl : sp.toNat % 8 = 0)
    (u0 : MachineState) (hu0pc : u0.pc = 0x1aa8#64) (hu0sp : u0.getReg .x2 = sp)
    (hu0_10 : u0.getReg .x10 = BitVec.ofNat 64 w0Base)
    (hu0_11 : u0.getReg .x11 = BitVec.ofNat 64 pos)
    (hu0_12 : u0.getReg .x12 = BitVec.ofNat 64 cap)
    (hu0_5  : u0.getReg .x5  = BitVec.ofNat 64 dVal)
    (hu0_6  : u0.getReg .x6  = BitVec.ofNat 64 narrSlot) :
    ∃ u1 : MachineState,
      Steps signImage u0 10 10 u1 ∧
      u1.pc = 0x1ad0#64 ∧
      u1.getReg .x2 = sp - 48#64 ∧
      u1.getReg .x10 = BitVec.ofNat 64 w0Base ∧
      u1.getReg .x11 = BitVec.ofNat 64 pos ∧
      u1.getReg .x12 = 0#64 ∧
      u1.getReg .x13 = BitVec.ofNat 64 (cap - dVal) ∧
      u1.getMem (sp - 48#64) = u0.getReg .x1 ∧
      u1.getMem (sp - 40#64) = BitVec.ofNat 64 w0Base ∧
      u1.getMem (sp - 32#64) = BitVec.ofNat 64 pos ∧
      u1.getMem (sp - 24#64) = BitVec.ofNat 64 (cap - dVal) ∧
      u1.getMem (sp - 16#64) = BitVec.ofNat 64 dVal ∧
      u1.getMem (sp - 8#64)  = BitVec.ofNat 64 narrSlot ∧
      RegsPreserved [.x2, .x7, .x12, .x13] u0 u1 ∧
      MemEqOutside [(sp.toNat - 48, sp.toNat)] u0 u1 := by
  have h8  : sp + 0xfffffffffffffff8#64 = sp - 8#64  := sp_add_neg sp _ 8  rfl (by omega) (by decide) (by decide)
  have h16 : sp + 0xfffffffffffffff0#64 = sp - 16#64 := sp_add_neg sp _ 16 rfl (by omega) (by decide) (by decide)
  have h24 : sp + 0xffffffffffffffe8#64 = sp - 24#64 := sp_add_neg sp _ 24 rfl (by omega) (by decide) (by decide)
  have h32 : sp + 0xffffffffffffffe0#64 = sp - 32#64 := sp_add_neg sp _ 32 rfl (by omega) (by decide) (by decide)
  have h40 : sp + 0xffffffffffffffd8#64 = sp - 40#64 := sp_add_neg sp _ 40 rfl (by omega) (by decide) (by decide)
  have h48 : sp + 0xffffffffffffffd0#64 = sp - 48#64 := sp_add_neg sp _ 48 rfl (by omega) (by decide) (by decide)
  have hval : ∀ k, 8 ≤ k → k ≤ 48 → k % 8 = 0 → accessValid (sp - BitVec.ofNat 64 k) 8 = true := by
    intro k hk1 hk2 hal; refine accessValid_of_nat _ 8 ?_ ?_
    · rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega)]; unfold RODATA_LO MEMORY_BYTES at *; omega
    · rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega)]; omega
  have hneSub : ∀ a b : Nat, 8 ≤ a → a ≤ 48 → 8 ≤ b → b ≤ 48 → a ≠ b →
      sp - BitVec.ofNat 64 a ≠ sp - BitVec.ofNat 64 b := fun a b ha1 ha2 hb1 hb2 hab heq => by
    have h := congrArg BitVec.toNat heq
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h; omega
  have hsubNat : BitVec.ofNat 64 cap - BitVec.ofNat 64 dVal = BitVec.ofNat 64 (cap - dVal) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hsub : CodeAt signImage 0x1aa8#64 fgoProBlk := fgo_code_sub (lo := 4) (len := 10) (by decide)
  have hobl : fgoProSym.res.obligs u0 := by
    simp only [Result.obligs, fgoProSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu0sp,
      h8, h16, h24, h32, h40, h48]
    exact ⟨hval 8 (by decide) (by decide) (by decide), hval 16 (by decide) (by decide) (by decide),
      hval 24 (by decide) (by decide) (by decide), hval 32 (by decide) (by decide) (by decide),
      hval 40 (by decide) (by decide) (by decide), hval 48 (by decide) (by decide) (by decide)⟩
  have hst : Steps signImage u0 10 10 (fgoProSym.res.st.toState u0 (fgoProSym.res.pc.eval u0)) :=
    Steps.of_eq (symRun_sound fgoProSym hsub u0 hu0pc hobl) rfl rfl
  set u1 := fgoProSym.res.st.toState u0 (fgoProSym.res.pc.eval u0) with hu1
  have hmem : MemEqOutside [(sp.toNat - 48, sp.toNat)] u0 u1 := SymState.memEqOutside u0 _ (by
    intro kv hkv addr had
    have hdisj := had (sp.toNat - 48, sp.toNat) List.mem_cons_self
    simp only [fgoProSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, hu0sp, h8, h16, h24, h32, h40, h48];
       intro heq; have h := congrArg BitVec.toNat heq; rw [BitVec.toNat_sub] at h
       simp only [BitVec.toNat_ofNat] at h; omega))
  refine ⟨u1, hst,
    by simp only [hu1, SymState.toState_pc, fgoProSym.res, E.eval],
    by simp only [hu1, SymState.toState_getReg, fgoProSym.res, RegFile.get, E.eval, BinOp.eval, hu0sp, h48],
    by simp only [hu1, SymState.toState_getReg, fgoProSym.res, RegFile.get, E.eval, hu0_10],
    by simp only [hu1, SymState.toState_getReg, fgoProSym.res, RegFile.get, E.eval, hu0_11],
    by simp only [hu1, SymState.toState_getReg, fgoProSym.res, RegFile.get, E.eval],
    by simp only [hu1, SymState.toState_getReg, fgoProSym.res, RegFile.get, E.eval, BinOp.eval, hu0_12, hu0_5, hsubNat],
    ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved fgoProPres u0 _, hmem⟩
  · simp only [hu1, SymState.toState_getMem, fgoProSym.res, memEval, Addr.eval, E.eval, hu0sp, h8, h16, h24, h32, h40, h48]
    repeat' first | rw [ite_true] | rw [if_neg (hneSub _ _ (by decide) (by decide) (by decide) (by decide) (by decide))]
  · simp only [hu1, SymState.toState_getMem, fgoProSym.res, memEval, Addr.eval, E.eval, hu0sp, hu0_10, h8, h16, h24, h32, h40, h48]
    repeat' first | rw [ite_true] | rw [if_neg (hneSub _ _ (by decide) (by decide) (by decide) (by decide) (by decide))]
  · simp only [hu1, SymState.toState_getMem, fgoProSym.res, memEval, Addr.eval, E.eval, hu0sp, hu0_11, h8, h16, h24, h32, h40, h48]
    repeat' first | rw [ite_true] | rw [if_neg (hneSub _ _ (by decide) (by decide) (by decide) (by decide) (by decide))]
  · simp only [hu1, SymState.toState_getMem, fgoProSym.res, memEval, Addr.eval, E.eval, BinOp.eval, hu0sp, hu0_12, hu0_5, hsubNat, h8, h16, h24, h32, h40, h48]
    repeat' first | rw [ite_true] | rw [if_neg (hneSub _ _ (by decide) (by decide) (by decide) (by decide) (by decide))]
  · simp only [hu1, SymState.toState_getMem, fgoProSym.res, memEval, Addr.eval, E.eval, hu0sp, hu0_5, h8, h16, h24, h32, h40, h48]
    repeat' first | rw [ite_true] | rw [if_neg (hneSub _ _ (by decide) (by decide) (by decide) (by decide) (by decide))]
  · simp only [hu1, SymState.toState_getMem, fgoProSym.res, memEval, Addr.eval, E.eval, hu0sp, hu0_6, h8, h16, h24, h32, h40, h48, ite_true]

theorem ftsGuardOpt_cycles_spec
    (w0Base pos thr cap dVal narrSlot : Nat)
    (hw0 : w0Base < 2 ^ 32) (hcap : cap < 256) (hd : dVal ≤ cap) (hthr : thr < 2 ^ 64)
    (hslot : narrSlot < 180) (isSave : Bool) (nd : Node)
    (sp : Word) (hspLo : 0x10000 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO) (_hspAl : sp.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = SG_PC_fts_guard_opt)
    (hsp : s.getReg .x2 = sp)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 w0Base)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 pos)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 cap)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 (if isSave then 1 else 0))
    (ha4 : s.getReg .x14 = nodeLo0 nd)
    (ha5 : s.getReg .x15 = nodeLo1 nd)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd))
    (ha7 : s.getReg .x17 = BitVec.ofNat 64 thr)
    (ht0 : s.getReg .x5  = BitVec.ofNat 64 dVal)
    (ht1 : s.getReg .x6  = BitVec.ofNat 64 narrSlot) :
    SimRun signImage s (ftsGuardOptComp w0Base pos thr cap dVal isSave nd) (60 + 28 * cap)
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        (InStep1 nd → InStep1 res.1 ∧ ∀ m, res.2 = some m → InStep1 m) ∧
        (thr = 0 → InChain nd → InChain res.1 ∧ ∀ m, res.2 = some m → InChain m) ∧
        RegsPreserved ftsGuardOptClob s t ∧
        (if isSave then
          (∃ mid, res.2 = some mid ∧ NarrSlotAt t narrSlot mid) ∧
          MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220),
            (0x2000 + 32 * narrSlot, 0x2000 + 32 * narrSlot + 32), (sp.toNat - 48, sp.toNat)] s t
         else
          res.2 = none ∧
          MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t) ∧
        c.steps ≤ 60 + 28 * cap ∧
        c.cycles ≤ 60 + (30 + ORACLE_QUERY_RISCV_CYCLES) * cap ∧
        c.blocks = cap ∧
        c.calls = cap) := by
  have hsubH : CodeAt signImage 0x1a98#64 fgoHeadBlk := fgo_code_sub (lo := 0) (len := 1) (by decide)
  have hstH : Steps signImage s 1 1 (fgoHeadSym.res.st.toState s (fgoHeadSym.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound fgoHeadSym hsubH s hpc trivial) rfl rfl
  set u0 := fgoHeadSym.res.st.toState s (fgoHeadSym.res.pc.eval s) with hu0
  have hregs0 : RegsPreserved ftsGuardOptClob s u0 := SymState.regsPreserved fgoHeadPres s _
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil fgoHeadNil s _
  have hu0_reg : ∀ r : Reg, u0.getReg r = s.getReg r := fun r =>
    SymState.regsPreserved fgoHeadPres0 s _ r (by simp)
  cases isSave
  · simp only [ftsGuardOptComp, Bool.false_eq_true, ↓reduceIte]
    have hu0pc : u0.pc = 0x1a9c#64 := by
      simp only [hu0, SymState.toState_pc, fgoHeadSym.res, E.eval, CmpOp.eval, ha3]; decide
    have hsubN : CodeAt signImage 0x1a9c#64 fgoNoSavBlk := fgo_code_sub (lo := 1) (len := 3) (by decide)
    have hstN : Steps signImage u0 3 3 (fgoNoSavSym.res.st.toState u0 (fgoNoSavSym.res.pc.eval u0)) :=
      Steps.of_eq (symRun_sound fgoNoSavSym hsubN u0 hu0pc trivial) rfl rfl
    set u2 := fgoNoSavSym.res.st.toState u0 (fgoNoSavSym.res.pc.eval u0) with hu2
    have hu2pc : u2.pc = SG_PC_run_chain := by
      simp only [hu2, SymState.toState_pc, fgoNoSavSym.res, E.eval, SG_PC_run_chain]
    have hregs1 : RegsPreserved ftsGuardOptClob s u2 :=
      hregs0.trans (SymState.regsPreserved fgoNoSavPres u0 _) (fun _ h => h) (fun _ h => h)
    have hmem1 : ∀ a, u2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil fgoNoSavNil u0 _ a).trans (hmem0 a)
    have hrc := runChain_spec_inv Base.codeAt_runChain_sign u2 hu2pc w0Base pos 0 cap thr hw0 (by omega) hthr nd
      (by simp only [hu2, SymState.toState_getReg, fgoNoSavSym.res, RegFile.get, E.eval, hu0_reg, ha0])
      (by simp only [hu2, SymState.toState_getReg, fgoNoSavSym.res, RegFile.get, E.eval, hu0_reg, ha1])
      (by simp only [hu2, SymState.toState_getReg, fgoNoSavSym.res, RegFile.get, E.eval])
      (by simp only [hu2, SymState.toState_getReg, fgoNoSavSym.res, RegFile.get, E.eval, hu0_reg, ha2])
      (by simp only [hu2, SymState.toState_getReg, fgoNoSavSym.res, RegFile.get, E.eval, hu0_reg, ha4])
      (by simp only [hu2, SymState.toState_getReg, fgoNoSavSym.res, RegFile.get, E.eval, hu0_reg, ha5])
      (by simp only [hu2, SymState.toState_getReg, fgoNoSavSym.res, RegFile.get, E.eval, hu0_reg, ha6])
      (by simp only [hu2, SymState.toState_getReg, fgoNoSavSym.res, RegFile.get, E.eval, hu0_reg, ha7])
    have hrc' : SimRun signImage u2 (do let top ← chainComp w0Base pos thr 0 cap nd; pure (top, none)) (12 + 28 * cap)
        (fun t res c =>
          t.pc = s.getReg .x1 &&& ~~~1#64 ∧
          t.getReg .x14 = nodeLo0 res.1 ∧
          t.getReg .x15 = nodeLo1 res.1 ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
          (InStep1 nd → InStep1 res.1 ∧ ∀ m, res.2 = some m → InStep1 m) ∧
          (thr = 0 → InChain nd → InChain res.1 ∧ ∀ m, res.2 = some m → InChain m) ∧
          RegsPreserved ftsGuardOptClob s t ∧
          (res.2 = none ∧ MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t) ∧
          c.steps ≤ 12 + 28 * cap ∧
          c.cycles ≤ 12 + (30 + ORACLE_QUERY_RISCV_CYCLES) * cap ∧
          c.blocks = cap ∧ c.calls = cap) := by
      refine (hrc.bind
        (m₂ := 0)
        (P₂ := fun _ _ c₁ u res c₂ =>
          u.pc = s.getReg .x1 &&& ~~~1#64 ∧
          u.getReg .x14 = nodeLo0 res.1 ∧
          u.getReg .x15 = nodeLo1 res.1 ∧
          u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
          (InStep1 nd → InStep1 res.1 ∧ ∀ m, res.2 = some m → InStep1 m) ∧
          (thr = 0 → InChain nd → InChain res.1 ∧ ∀ m, res.2 = some m → InChain m) ∧
          RegsPreserved ftsGuardOptClob s u ∧
          (res.2 = none ∧ MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s u) ∧
          c₁.steps ≤ 12 + 28 * cap ∧ c₁.cycles ≤ 12 + (30 + ORACLE_QUERY_RISCV_CYCLES) * cap ∧
          c₁.blocks = cap ∧ c₁.calls = cap ∧ c₂ = ExecCost.zero)
        fun t y _ ⟨htpc, ht14, ht15, ht16, htregs, htmem, hst, hcyc, hblk, hcal, h0, h1⟩ _ =>
        (SimRun.of_steps_val (y, (none : Option Node)) (Steps.refl t)).conseq (le_refl _) (by
          rintro u res c' ⟨rfl, rfl, rfl⟩ _
          have hrcSub : ∀ r, r ∈ runChainClob → r ∈ ftsGuardOptClob := by decide
          obtain ⟨htS1, htCh⟩ := inv_of_runChain h0 h1
          exact ⟨by rw [htpc, hregs1 .x1 (by decide)], ht14, ht15, ht16,
            fun hx => ⟨htS1 hx, fun _ h => by cases h⟩,
            fun hz hx => ⟨htCh hz hx, fun _ h => by cases h⟩,
            hregs1.trans htregs (fun r hr => hrcSub r hr) (fun _ h => h),
            ⟨rfl, fun a ha => (htmem a ha).trans (hmem1 a)⟩,
            hst, hcyc, hblk, hcal, rfl⟩)).conseq (by omega) ?_
      rintro t res c ⟨_, _, c₁, c₂, _, _, ⟨htpc, ht14, ht15, ht16, htS1, htCh, htregs, htmem, hst, hcyc, hblk, hcal, rfl⟩, _, hc⟩ _
      exact ⟨htpc, ht14, ht15, ht16, htS1, htCh, htregs, htmem,
        by rw [hc]; simpa using hst, by rw [hc]; simpa using hcyc,
        by rw [hc]; simpa using hblk, by rw [hc]; simpa using hcal⟩
    refine (SimRun.steps_then (hstH.trans hstN) hrc').conseq (by omega) ?_
    rintro t res c ⟨c', ⟨htpc, ht14, ht15, ht16, htS1, htCh, htregs, htmem, hst, hcyc, hblk, hcal⟩, _, rfl⟩ _
    exact ⟨htpc, ht14, ht15, ht16, htS1, htCh, htregs, htmem,
      by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega,
      by simp [ExecCost.add, hblk], by simp [ExecCost.add, hcal]⟩
  · simp only [ftsGuardOptComp, ↓reduceIte]
    have hu0pc : u0.pc = 0x1aa8#64 := by
      simp only [hu0, SymState.toState_pc, fgoHeadSym.res, E.eval, CmpOp.eval, ha3]; decide
    obtain ⟨u1, hstPro, hu1pc, hu1sp, hu1_10, hu1_11, hu1_12, hu1_13,
      hmemRa, hmemW0, hmemPos, hmemPre, hmemDVal, hmemSlot, hregsPro, hmemPro⟩ :=
      fgo_pro_steps w0Base pos cap dVal narrSlot hd sp hspLo hspHi _hspAl u0 hu0pc
        (by rw [hu0_reg, hsp]) (by rw [hu0_reg, ha0]) (by rw [hu0_reg, ha1])
        (by rw [hu0_reg, ha2]) (by rw [hu0_reg, ht0]) (by rw [hu0_reg, ht1])
    have hu1_14 : u1.getReg .x14 = nodeLo0 nd := by rw [hregsPro .x14 (by decide), hu0_reg, ha4]
    have hu1_15 : u1.getReg .x15 = nodeLo1 nd := by rw [hregsPro .x15 (by decide), hu0_reg, ha5]
    have hu1_16 : u1.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd) := by rw [hregsPro .x16 (by decide), hu0_reg, ha6]
    have hu1_17 : u1.getReg .x17 = BitVec.ofNat 64 thr := by rw [hregsPro .x17 (by decide), hu0_reg, ha7]
    have hsubPro : ∀ r ∈ ([.x2, .x7, .x12, .x13] : List Reg), r ∈ (.x2 :: ftsGuardOptClob) := by
      unfold ftsGuardOptClob; decide
    have hregs01 : RegsPreserved (.x2 :: ftsGuardOptClob) s u1 :=
      hregs0.trans hregsPro (fun _ h => List.mem_cons_of_mem _ h) hsubPro
    have hmem01 : MemEqOutside [(sp.toNat - 48, sp.toNat)] s u1 := fun a ha => (hmemPro a ha).trans (hmem0 a)
    have hjal1 := fgo_jal_ra_at (lo := 14) (w := 0x8edff0ef#32) (off := 0x1ff8ec#21) (by decide)
      (by decide) rfl u1 hu1pc
    set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1ff8ec#21) with hu2
    have hu2pc : u2.pc = SG_PC_run_chain := by
      change u1.pc + signExtend21 0x1ff8ec#21 = SG_PC_run_chain; rw [hu1pc, SG_PC_run_chain]; decide
    have hu2_reg : ∀ r, r ≠ .x1 → u2.getReg r = u1.getReg r := fun r hr => by
      rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
    have hrc1 := runChain_spec_inv Base.codeAt_runChain_sign u2 hu2pc w0Base pos 0 (cap - dVal) thr hw0 (by omega) hthr nd
      (by rw [hu2_reg .x10 (by decide), hu1_10])
      (by rw [hu2_reg .x11 (by decide), hu1_11])
      (by rw [hu2_reg .x12 (by decide), hu1_12])
      (by rw [hu2_reg .x13 (by decide), hu1_13])
      (by rw [hu2_reg .x14 (by decide), hu1_14])
      (by rw [hu2_reg .x15 (by decide), hu1_15])
      (by rw [hu2_reg .x16 (by decide), hu1_16])
      (by rw [hu2_reg .x17 (by decide), hu1_17])
    have hspDisjRC : ∀ k, 8 ≤ k → k ≤ 48 → ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)),
        (sp - BitVec.ofNat 64 k).toNat < r.1 ∨ r.2 ≤ (sp - BitVec.ofNat 64 k).toNat := by
      intro k hk1 hk2 r hr
      have hsub : (sp - BitVec.ofNat 64 k).toNat = sp.toNat - k := by
        rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega)]; omega
      rcases List.mem_cons.mp hr with rfl | h1
      · right; rw [hsub]; omega
      · simp at h1; subst h1; right; rw [hsub]; omega
    have hnarrDisjRC : ∀ off, off ≤ 24 → ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)),
        (narrAddr narrSlot + BitVec.ofNat 64 off).toNat < r.1 ∨ r.2 ≤ (narrAddr narrSlot + BitVec.ofNat 64 off).toNat := by
      intro off hoff r hr
      have hna : (narrAddr narrSlot + BitVec.ofNat 64 off).toNat = 0x2000 + 32 * narrSlot + off :=
        narrAddr_add_toNat narrSlot off hslot hoff
      rcases List.mem_cons.mp hr with rfl | h1
      · right; rw [hna]; omega
      · simp at h1; subst h1; right; rw [hna]; omega
    have hrcSub : ∀ r, r ∈ runChainClob → r ∈ ftsGuardOptClob := by decide
    have hwnSub : ∀ r, r ∈ writeNarrClob → r ∈ ftsGuardOptClob := by decide
    have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h heq => h (congrArg BitVec.toNat heq)
    have hvalSub : ∀ k, 8 ≤ k → k ≤ 48 → k % 8 = 0 →
        accessValid ((sp - 48#64) + BitVec.ofNat 64 (48 - k)) 8 = true := by
      intro k hk1 hk2 hal; rw [sp_sub48_add_off sp (48 - k) k (by omega) (by omega) (by omega)]
      refine accessValid_of_nat _ 8 ?_ ?_
      · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold RODATA_LO MEMORY_BYTES at *; omega
      · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hStep1 : SimRun signImage s (chainComp w0Base pos thr 0 (cap - dVal) nd)
        (24 + 28 * (cap - dVal))
        (fun u3 mid c =>
          (u3.pc = 0x1ad4#64 ∧
           u3.getReg .x14 = nodeLo0 mid ∧
           u3.getReg .x15 = nodeLo1 mid ∧
           u3.getReg .x16 = BitVec.ofNat 64 (nodeHiBit mid) ∧
           (InStep1 nd → InStep1 mid) ∧
           (thr = 0 → InChain nd → InChain mid) ∧
           RegsPreserved (.x1 :: .x2 :: ftsGuardOptClob) s u3 ∧
           u3.getReg .x2 = sp - 48#64 ∧
           u3.getMem (sp - 48#64) = s.getReg .x1 ∧
           u3.getMem (sp - 40#64) = BitVec.ofNat 64 w0Base ∧
           u3.getMem (sp - 32#64) = BitVec.ofNat 64 pos ∧
           u3.getMem (sp - 24#64) = BitVec.ofNat 64 (cap - dVal) ∧
           u3.getMem (sp - 16#64) = BitVec.ofNat 64 dVal ∧
           u3.getMem (sp - 8#64) = BitVec.ofNat 64 narrSlot ∧
           MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (sp.toNat - 48, sp.toNat)] s u3) ∧
          c.steps ≤ 24 + 28 * (cap - dVal) ∧
          c.cycles ≤ 24 + (30 + ORACLE_QUERY_RISCV_CYCLES) * (cap - dVal) ∧
          c.blocks = cap - dVal ∧ c.calls = cap - dVal) := by
      refine (SimRun.steps_then ((hstH.trans hstPro).trans hjal1) hrc1).conseq (by omega) ?_
      rintro u3 mid c ⟨c', ⟨hu3pc, hu3_14, hu3_15, hu3_16, hregsRC1, hmemRC1, hst', hcyc', hblk', hcal', h0', h1'⟩, _, rfl⟩ _
      obtain ⟨hmS1, hmCh⟩ := inv_of_runChain h0' h1'
      have hu3sp : u3.getReg .x2 = sp - 48#64 := by
        rw [hregsRC1 .x2 (by decide), hu2_reg .x2 (by decide), hu1sp]
      have hu3_ra : u3.getMem (sp - 48#64) = s.getReg .x1 := by
        rw [hmemRC1 _ (hspDisjRC 48 (by decide) (by decide)), hu2, MachineState.getMem_setPC,
          MachineState.getMem_setReg, hmemRa, hu0_reg]
      have hu3_w0 : u3.getMem (sp - 40#64) = BitVec.ofNat 64 w0Base := by
        rw [hmemRC1 _ (hspDisjRC 40 (by decide) (by decide)), hu2, MachineState.getMem_setPC,
          MachineState.getMem_setReg, hmemW0]
      have hu3_pos : u3.getMem (sp - 32#64) = BitVec.ofNat 64 pos := by
        rw [hmemRC1 _ (hspDisjRC 32 (by decide) (by decide)), hu2, MachineState.getMem_setPC,
          MachineState.getMem_setReg, hmemPos]
      have hu3_pre : u3.getMem (sp - 24#64) = BitVec.ofNat 64 (cap - dVal) := by
        rw [hmemRC1 _ (hspDisjRC 24 (by decide) (by decide)), hu2, MachineState.getMem_setPC,
          MachineState.getMem_setReg, hmemPre]
      have hu3_dVal : u3.getMem (sp - 16#64) = BitVec.ofNat 64 dVal := by
        rw [hmemRC1 _ (hspDisjRC 16 (by decide) (by decide)), hu2, MachineState.getMem_setPC,
          MachineState.getMem_setReg, hmemDVal]
      have hu3_slot : u3.getMem (sp - 8#64) = BitVec.ofNat 64 narrSlot := by
        rw [hmemRC1 _ (hspDisjRC 8 (by decide) (by decide)), hu2, MachineState.getMem_setPC,
          MachineState.getMem_setReg, hmemSlot]
      refine ⟨⟨?_, hu3_14, hu3_15, hu3_16, hmS1, hmCh, ?_, hu3sp, hu3_ra, hu3_w0, hu3_pos,
        hu3_pre, hu3_dVal, hu3_slot, ?_⟩,
        by change 1 + 10 + 1 + c'.steps ≤ _; omega,
        by change 1 + 10 + 1 + c'.cycles ≤ _; omega,
        by simp [ExecCost.add, hblk'], by simp [ExecCost.add, hcal']⟩
      · rw [hu3pc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc]; decide
      · have hu2p : RegsPreserved [.x1] u1 u2 := fun r hr => hu2_reg r (by intro h; subst h; simp at hr)
        have hsub1 : ∀ r ∈ ([.x1] : List Reg), r ∈ (.x1 :: .x2 :: ftsGuardOptClob) := by simp
        have hsubRC : ∀ r ∈ runChainClob, r ∈ (.x1 :: .x2 :: ftsGuardOptClob) := fun r hr =>
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hrcSub r hr))
        exact hregs01.trans (hu2p.trans hregsRC1 hsub1 hsubRC) (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h)
      · intro a ha
        have haRC : ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)), a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
          intro r hr; rcases List.mem_cons.mp hr with rfl | h1
          · exact ha _ (by simp)
          · simp at h1; subst h1; exact ha _ (by simp)
        have haSp : ∀ r ∈ [(sp.toNat - 48, sp.toNat)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
          intro r hr; simp at hr; subst hr; exact ha _ (by simp)
        rw [hmemRC1 a haRC, hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem01 a haSp]
    have hBound := simRun_bind_cost hStep1
      (m₂ := 30 + 28 * dVal) (y₂ := 30 + (30 + ORACLE_QUERY_RISCV_CYCLES) * dVal) (b₂ := dVal) (k₂ := dVal)
      (Q := fun t (res : Node × Option Node) =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        (InStep1 nd → InStep1 res.1 ∧ ∀ m, res.2 = some m → InStep1 m) ∧
        (thr = 0 → InChain nd → InChain res.1 ∧ ∀ m, res.2 = some m → InChain m) ∧
        RegsPreserved ftsGuardOptClob s t ∧
        (∃ mid, res.2 = some mid ∧ NarrSlotAt t narrSlot mid) ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220),
          (0x2000 + 32 * narrSlot, 0x2000 + 32 * narrSlot + 32), (sp.toNat - 48, sp.toNat)] s t)
      (fun u3 mid ⟨hu3pc, hu3_14, hu3_15, hu3_16, hmS1, hmCh, hregsS3, hu3sp, hu3_ra,
          hu3_w0, hu3_pos, hu3_pre, hu3_dVal, hu3_slot, hmemS3⟩ => by
        have hsub34 : CodeAt signImage 0x1ad4#64 fgoLdSlot := fgo_code_sub (lo := 15) (len := 1) (by decide)
        have hobl34 : fgoLdSlotS.res.obligs u3 := by
          simp only [Result.obligs, fgoLdSlotS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu3sp]
          exact hvalSub 8 (by decide) (by decide) (by decide)
        have hst34 : Steps signImage u3 1 1 (fgoLdSlotS.res.st.toState u3 (fgoLdSlotS.res.pc.eval u3)) :=
          Steps.of_eq (symRun_sound fgoLdSlotS hsub34 u3 hu3pc hobl34) rfl rfl
        set u4 := fgoLdSlotS.res.st.toState u3 (fgoLdSlotS.res.pc.eval u3) with hu4
        have hu4pc : u4.pc = 0x1ad8#64 := by simp only [hu4, SymState.toState_pc, fgoLdSlotS.res, E.eval]
        have hu4_10 : u4.getReg .x10 = BitVec.ofNat 64 narrSlot := by
          simp only [hu4, SymState.toState_getReg, fgoLdSlotS.res, RegFile.get, E.eval, BinOp.eval, hu3sp,
            sp_sub48_add_off sp 40 8 (by omega) (by decide) (by decide), hu3_slot]
        have hregs34 : RegsPreserved fgoInnerClob u3 u4 := SymState.regsPreserved fgoLdSlotP u3 _
        have hmem34 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil fgoLdSlotNil u3 _
        have hjal2 := fgo_jal_ra_at (lo := 16) (w := 0xa0dff0ef#32) (off := 0x1ffa0c#21) (by decide)
          (by decide) rfl u4 hu4pc
        set u5 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 0x1ffa0c#21) with hu5
        have hu5pc : u5.pc = SG_PC_write_narr := by
          change u4.pc + signExtend21 0x1ffa0c#21 = SG_PC_write_narr; rw [hu4pc, SG_PC_write_narr]; decide
        have hu5_reg : ∀ r, r ≠ .x1 → u5.getReg r = u4.getReg r := fun r hr => by
          rw [hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
        obtain ⟨u6, hstWN, hu6pc, hu6n0, hu6n1, hu6n2, hu6n3, hregsWN, hmemWN⟩ :=
          writeNarr_spec FtsGuardOpt.codeAt_writeNarr_sign u5 hu5pc narrSlot hslot (by rw [hu5_reg .x10 (by decide), hu4_10])
        have hu6pc' : u6.pc = 0x1adc#64 := by
          rw [hu6pc, hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu4pc]; decide
        have hmemS5 : ∀ a, u5.getMem a = u3.getMem a := fun a => by rw [hu5, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem34]
        have haWN_sp : ∀ k, 8 ≤ k → k ≤ 48 →
            ∀ r ∈ [(0x2000 + 32 * narrSlot, 0x2000 + 32 * narrSlot + 32)],
              (sp - BitVec.ofNat 64 k).toNat < r.1 ∨ r.2 ≤ (sp - BitVec.ofNat 64 k).toNat := by
          intro k hk1 hk2 r hr; simp at hr; subst hr; right
          rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega)]; omega
        have hu6sp : u6.getReg .x2 = sp - 48#64 := by
          rw [hregsWN .x2 (by decide), hu5_reg .x2 (by decide), hregs34 .x2 (by decide), hu3sp]
        have hu6Narr : NarrSlotAt u6 narrSlot mid := by
          have h14 : u5.getReg .x14 = nodeLo0 mid := by rw [hu5_reg .x14 (by decide)]; simp only [hu4, SymState.toState_getReg, fgoLdSlotS.res, RegFile.get, E.eval, hu3_14]
          have h15 : u5.getReg .x15 = nodeLo1 mid := by rw [hu5_reg .x15 (by decide)]; simp only [hu4, SymState.toState_getReg, fgoLdSlotS.res, RegFile.get, E.eval, hu3_15]
          have h16 : u5.getReg .x16 = BitVec.ofNat 64 (nodeHiBit mid) := by rw [hu5_reg .x16 (by decide)]; simp only [hu4, SymState.toState_getReg, fgoLdSlotS.res, RegFile.get, E.eval, hu3_16]
          exact ⟨hu6n0.trans h14, hu6n1.trans h15, hu6n2.trans h16, hu6n3⟩
        have hsub67 : CodeAt signImage 0x1adc#64 fgoLdTail := fgo_code_sub (lo := 17) (len := 4) (by decide)
        have hobl67 : fgoLdTailS.res.obligs u6 := by
          simp only [Result.obligs, fgoLdTailS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu6sp]
          exact ⟨by simpa using hvalSub 16 (by decide) (by decide) (by decide),
            by simpa using hvalSub 24 (by decide) (by decide) (by decide),
            by simpa using hvalSub 32 (by decide) (by decide) (by decide),
            by simpa using hvalSub 40 (by decide) (by decide) (by decide)⟩
        have hst67 : Steps signImage u6 4 4 (fgoLdTailS.res.st.toState u6 (fgoLdTailS.res.pc.eval u6)) :=
          Steps.of_eq (symRun_sound fgoLdTailS hsub67 u6 hu6pc' hobl67) rfl rfl
        set u7 := fgoLdTailS.res.st.toState u6 (fgoLdTailS.res.pc.eval u6) with hu7
        have hu7pc : u7.pc = 0x1aec#64 := by simp only [hu7, SymState.toState_pc, fgoLdTailS.res, E.eval]
        have hregs67 : RegsPreserved fgoInnerClob u6 u7 := SymState.regsPreserved fgoLdTailP u6 _
        have hmem67 : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil fgoLdTailNil u6 _
        have hjal3 := fgo_jal_ra_at (lo := 21) (w := 0x8d1ff0ef#32) (off := 0x1ff8d0#21) (by decide)
          (by decide) rfl u7 hu7pc
        set u8 := (u7.setReg .x1 (u7.pc + 4#64)).setPC (u7.pc + signExtend21 0x1ff8d0#21) with hu8
        have hu8pc : u8.pc = SG_PC_run_chain := by
          change u7.pc + signExtend21 0x1ff8d0#21 = SG_PC_run_chain; rw [hu7pc, SG_PC_run_chain]; decide
        have hu8_reg : ∀ r, r ≠ .x1 → u8.getReg r = u7.getReg r := fun r hr => by
          rw [hu8, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
        have hu4_14 : u4.getReg .x14 = nodeLo0 mid := by
          rw [show u4.getReg .x14 = u3.getReg .x14 from by simp only [hu4, SymState.toState_getReg, fgoLdSlotS.res, RegFile.get, E.eval], hu3_14]
        have hu4_15 : u4.getReg .x15 = nodeLo1 mid := by
          rw [show u4.getReg .x15 = u3.getReg .x15 from by simp only [hu4, SymState.toState_getReg, fgoLdSlotS.res, RegFile.get, E.eval], hu3_15]
        have hu4_16 : u4.getReg .x16 = BitVec.ofNat 64 (nodeHiBit mid) := by
          rw [show u4.getReg .x16 = u3.getReg .x16 from by simp only [hu4, SymState.toState_getReg, fgoLdSlotS.res, RegFile.get, E.eval], hu3_16]
        have hu6_14 : u6.getReg .x14 = nodeLo0 mid := by rw [hregsWN .x14 (by decide), hu5_reg .x14 (by decide), hu4_14]
        have hu6_15 : u6.getReg .x15 = nodeLo1 mid := by rw [hregsWN .x15 (by decide), hu5_reg .x15 (by decide), hu4_15]
        have hu6_16 : u6.getReg .x16 = BitVec.ofNat 64 (nodeHiBit mid) := by rw [hregsWN .x16 (by decide), hu5_reg .x16 (by decide), hu4_16]
        have hu7_10 : u7.getReg .x10 = BitVec.ofNat 64 w0Base := by
          simp only [hu7, SymState.toState_getReg, fgoLdTailS.res, RegFile.get, E.eval, BinOp.eval, hu6sp,
            sp_sub48_add_off sp 8 40 (by omega) (by decide) (by decide)]
          rw [hmemWN _ (haWN_sp 40 (by decide) (by decide)), hmemS5]; exact hu3_w0
        have hu7_11 : u7.getReg .x11 = BitVec.ofNat 64 pos := by
          simp only [hu7, SymState.toState_getReg, fgoLdTailS.res, RegFile.get, E.eval, BinOp.eval, hu6sp,
            sp_sub48_add_off sp 16 32 (by omega) (by decide) (by decide)]
          rw [hmemWN _ (haWN_sp 32 (by decide) (by decide)), hmemS5]; exact hu3_pos
        have hu7_12 : u7.getReg .x12 = BitVec.ofNat 64 (cap - dVal) := by
          simp only [hu7, SymState.toState_getReg, fgoLdTailS.res, RegFile.get, E.eval, BinOp.eval, hu6sp,
            sp_sub48_add_off sp 24 24 (by omega) (by decide) (by decide)]
          rw [hmemWN _ (haWN_sp 24 (by decide) (by decide)), hmemS5]; exact hu3_pre
        have hu7_13 : u7.getReg .x13 = BitVec.ofNat 64 dVal := by
          simp only [hu7, SymState.toState_getReg, fgoLdTailS.res, RegFile.get, E.eval, BinOp.eval, hu6sp,
            sp_sub48_add_off sp 32 16 (by omega) (by decide) (by decide)]
          rw [hmemWN _ (haWN_sp 16 (by decide) (by decide)), hmemS5]; exact hu3_dVal
        have hu7_14 : u7.getReg .x14 = nodeLo0 mid := by
          simp only [hu7, SymState.toState_getReg, fgoLdTailS.res, RegFile.get, E.eval, hu6_14]
        have hu7_15 : u7.getReg .x15 = nodeLo1 mid := by
          simp only [hu7, SymState.toState_getReg, fgoLdTailS.res, RegFile.get, E.eval, hu6_15]
        have hu7_16 : u7.getReg .x16 = BitVec.ofNat 64 (nodeHiBit mid) := by
          simp only [hu7, SymState.toState_getReg, fgoLdTailS.res, RegFile.get, E.eval, hu6_16]
        have hu7_17 : u7.getReg .x17 = BitVec.ofNat 64 thr := by
          rw [hregs67 .x17 (by decide), hregsWN .x17 (by decide), hu5_reg .x17 (by decide), hregs34 .x17 (by decide),
            hregsS3 .x17 (by unfold ftsGuardOptClob; decide), ha7]
        have hrc2 := runChain_spec_inv Base.codeAt_runChain_sign u8 hu8pc w0Base pos (cap - dVal) dVal thr hw0 (by omega) hthr mid
          (by rw [hu8_reg .x10 (by decide), hu7_10]) (by rw [hu8_reg .x11 (by decide), hu7_11])
          (by rw [hu8_reg .x12 (by decide), hu7_12]) (by rw [hu8_reg .x13 (by decide), hu7_13])
          (by rw [hu8_reg .x14 (by decide), hu7_14]) (by rw [hu8_reg .x15 (by decide), hu7_15])
          (by rw [hu8_reg .x16 (by decide), hu7_16]) (by rw [hu8_reg .x17 (by decide), hu7_17])
        have hst38 : Steps signImage u3 15 15 u8 :=
          Steps.of_eq ((hst34.trans hjal2).trans ((hstWN.trans hst67).trans hjal3)) rfl rfl
        have hMidSteps := SimRun.steps_then hst38 hrc2
        have hStepBind := hMidSteps.bind
          (ideal₂ := fun top => pure (top, some mid))
          (m₂ := 3)
          (P₂ := fun _ _ c₁ t res c₂ =>
            (t.pc = s.getReg .x1 &&& ~~~1#64 ∧
             t.getReg .x14 = nodeLo0 res.1 ∧
             t.getReg .x15 = nodeLo1 res.1 ∧
             t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
             (InStep1 nd → InStep1 res.1 ∧ ∀ m, res.2 = some m → InStep1 m) ∧
             (thr = 0 → InChain nd → InChain res.1 ∧ ∀ m, res.2 = some m → InChain m) ∧
             RegsPreserved ftsGuardOptClob s t ∧
             (∃ mid', res.2 = some mid' ∧ NarrSlotAt t narrSlot mid') ∧
             MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220),
               (0x2000 + 32 * narrSlot, 0x2000 + 32 * narrSlot + 32), (sp.toNat - 48, sp.toNat)] s t) ∧
            c₁.steps ≤ 27 + 28 * dVal ∧
            c₁.cycles ≤ 27 + (30 + ORACLE_QUERY_RISCV_CYCLES) * dVal ∧
            c₁.blocks = dVal ∧ c₁.calls = dVal ∧ c₂ = ⟨3, 3, 0, 0⟩)
          (fun u9 top c1 ⟨c', ⟨hu9pc, hu9_14, hu9_15, hu9_16, hregsRC2, hmemRC2, hst9, hcyc9, hblk9, hcal9, h0'', h1''⟩, _, hc1_eq⟩ _ => by
            subst hc1_eq
            obtain ⟨htS1, htCh⟩ := inv_of_runChain h0'' h1''
            have hu9pc' : u9.pc = 0x1af0#64 := by
              rw [hu9pc, hu8, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu7pc]; decide
            have hu9sp : u9.getReg .x2 = sp - 48#64 := by
              rw [hregsRC2 .x2 (by decide), hu8_reg .x2 (by decide), hregs67 .x2 (by decide), hu6sp]
            have hsubEpi : CodeAt signImage 0x1af0#64 fgoEpiBlk := fgo_code_sub (lo := 22) (len := 2) (by decide)
            have hoblEpi : fgoEpiSym.res.obligs u9 := by
              simp only [Result.obligs, fgoEpiSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu9sp]
              exact hvalSub 48 (by decide) (by decide) (by decide)
            have hstEpi : Steps signImage u9 2 2 (fgoEpiSym.res.st.toState u9 (fgoEpiSym.res.pc.eval u9)) :=
              Steps.of_eq (symRun_sound fgoEpiSym hsubEpi u9 hu9pc' hoblEpi) rfl rfl
            set u10 := fgoEpiSym.res.st.toState u9 (fgoEpiSym.res.pc.eval u9) with hu10
            have hu10pc : u10.pc = 0x1af8#64 := by simp only [hu10, SymState.toState_pc, fgoEpiSym.res, E.eval]
            have hsubRet : CodeAt signImage 0x1af8#64 [0x00008067#32] := by
              have h := fgo_code_sub (lo := 24) (len := 1) (by decide)
              rwa [show (fgoWords.drop 24).take 1 = [0x00008067#32] from rfl] at h
            have hret := Steps.of_ret hsubRet 0 rfl u10 hu10pc
            have hregsEpi : RegsPreserved [.x1, .x2] u9 u10 := SymState.regsPreserved fgoEpiPres u9 _
            have hmemEpi : ∀ a, u10.getMem a = u9.getMem a := SymState.memEq_of_nil fgoEpiNil u9 _
            have hu9Ra : u9.getMem (sp - 48#64) = s.getReg .x1 := by
              rw [hmemRC2 _ (hspDisjRC 48 (by decide) (by decide)), hu8, MachineState.getMem_setPC,
                MachineState.getMem_setReg, hmem67, hmemWN _ (haWN_sp 48 (by decide) (by decide)),
                hmemS5, hu3_ra]
            refine (SimRun.of_steps_val (top, some mid) (Steps.of_eq (hstEpi.trans hret) rfl rfl)).conseq (le_refl _) ?_
            rintro t res c2 ⟨rfl, rfl, rfl⟩ _
            refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
              by change 15 + c'.steps ≤ _; omega, by change 15 + c'.cycles ≤ _; omega,
              by simp [ExecCost.add, hblk9], by simp [ExecCost.add, hcal9], rfl⟩
            · change u10.getReg .x1 &&& ~~~1#64 = _
              simp only [hu10, SymState.toState_getReg, fgoEpiSym.res, RegFile.get, E.eval, hu9sp, hu9Ra]
            · rw [MachineState.getReg_setPC, hregsEpi .x14 (by decide), hu9_14]
            · rw [MachineState.getReg_setPC, hregsEpi .x15 (by decide), hu9_15]
            · rw [MachineState.getReg_setPC, hregsEpi .x16 (by decide), hu9_16]
            · intro hnd; refine ⟨htS1 (hmS1 hnd), fun m hm => by cases hm; exact hmS1 hnd⟩
            · intro hz hnd; refine ⟨htCh hz (hmCh hz hnd), fun m hm => by cases hm; exact hmCh hz hnd⟩
            · intro r hr; rw [MachineState.getReg_setPC]
              by_cases hr1 : r = .x1
              · subst hr1; simp only [hu10, SymState.toState_getReg, fgoEpiSym.res, RegFile.get, E.eval, hu9sp, hu9Ra]
              · by_cases hr2 : r = .x2
                · subst hr2; simp only [hu10, SymState.toState_getReg, fgoEpiSym.res, RegFile.get, E.eval, BinOp.eval, hu9sp,
                    sp_sub_add48 sp (by omega), hsp]
                · rw [hregsEpi r (by simp [hr1, hr2]), hregsRC2 r (fun hm => hr (hrcSub r hm)),
                    hu8_reg r hr1, hregs67 r (by simp [fgoInnerClob, hr1, hr]),
                    hregsWN r (fun hm => hr (hwnSub r hm)), hu5_reg r hr1,
                    hregs34 r (by simp [fgoInnerClob, hr1, hr]), hregsS3 r (by simp [hr1, hr2, hr])]
            · refine ⟨mid, rfl, ⟨?_, ?_, ?_, ?_⟩⟩ <;> rw [MachineState.getMem_setPC, hmemEpi]
              · rw [hmemRC2 _ (by simpa [BitVec.add_zero] using hnarrDisjRC 0 (by decide)),
                  hu8, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem67]; exact hu6Narr.1
              · rw [hmemRC2 _ (hnarrDisjRC 8 (by decide)),
                  hu8, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem67]; exact hu6Narr.2.1
              · rw [hmemRC2 _ (hnarrDisjRC 16 (by decide)),
                  hu8, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem67]; exact hu6Narr.2.2.1
              · rw [hmemRC2 _ (hnarrDisjRC 24 (by decide)),
                  hu8, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem67]; exact hu6Narr.2.2.2
            · intro a ha
              have haRC : ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)), a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
                intro r hr; rcases List.mem_cons.mp hr with rfl | h1
                · exact ha _ (by simp)
                · simp at h1; subst h1; exact ha _ (by simp)
              have haWN : ∀ r ∈ [(0x2000 + 32 * narrSlot, 0x2000 + 32 * narrSlot + 32)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
                intro r hr; simp at hr; subst hr; exact ha _ (by simp)
              have haS3 : ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220), (sp.toNat - 48, sp.toNat)] : List (Nat × Nat)),
                  a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
                intro r hr; rcases List.mem_cons.mp hr with rfl | h1
                · exact ha _ (by simp)
                · rcases List.mem_cons.mp h1 with rfl | h2
                  · exact ha _ (by simp)
                  · simp at h2; subst h2; exact ha _ (by simp)
              rw [MachineState.getMem_setPC, hmemEpi, hmemRC2 a haRC, hu8, MachineState.getMem_setPC,
                MachineState.getMem_setReg, hmem67, hmemWN a haWN, hmemS5, hmemS3 a haS3])
        refine hStepBind.conseq (by omega) ?_
        rintro t res c ⟨_, _, _, _, _, _, ⟨hq, hst1, hcyc1, hblk1, hcal1, hc2⟩, _, hc⟩ _
        rw [hc2] at hc
        exact ⟨hq, by rw [hc]; simp [ExecCost.add]; omega, by rw [hc]; simp [ExecCost.add]; omega,
          by rw [hc]; simp [ExecCost.add, hblk1], by rw [hc]; simp [ExecCost.add, hcal1]⟩)
    refine hBound.conseq (by omega) ?_
    rintro t res c ⟨⟨htpc, ht14, ht15, ht16, htS1, htCh, htregs, htN, htmem⟩, hst, hcyc, hblk, hcal⟩ _
    have hmul : (30 + ORACLE_QUERY_RISCV_CYCLES) * (cap - dVal) + (30 + ORACLE_QUERY_RISCV_CYCLES) * dVal =
        (30 + ORACLE_QUERY_RISCV_CYCLES) * cap := by rw [← Nat.mul_add, Nat.sub_add_cancel hd]
    exact ⟨htpc, ht14, ht15, ht16, htS1, htCh, htregs, ⟨htN, htmem⟩, by omega, by omega, by omega, by omega⟩

/-! ============================================================================
    SECTION 3: Pure FTS Guard / Merge / Term Monadic Specs (`Wire` queries)
    ============================================================================ -/

def ftsGuardRed (isTermLeaf : Bool) (st : Nat) (ans : BitVec 256) : Node :=
  if isTermLeaf ∧ st = 0 then step1NodeOf ans else chainNodeOf ans

def ftsGuardChainM (pos s j who idx : Nat) (isTermLeaf : Bool) :
    Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, nd => pure nd
  | start, steps + 1, nd => do
      let ans ← HashSpec.query (wireFtsGuard pos s j who idx start nd)
      ftsGuardChainM pos s j who idx isTermLeaf (start + 1) steps (ftsGuardRed isTermLeaf start ans)

def ftsGuardWithSave (pos s j who idx cap : Nat) (isTermLeaf : Bool)
    (saveD : Option Nat) (nd : Node) : OracleComp HashSpec (Node × Option Node) :=
  match saveD with
  | none => do
      let e ← ftsGuardChainM pos s j who idx isTermLeaf 0 cap nd
      pure (e, none)
  | some d => do
      let pre := cap - d
      let mid ← ftsGuardChainM pos s j who idx isTermLeaf 0 pre nd
      let e ← ftsGuardChainM pos s j who idx isTermLeaf pre d mid
      pure (e, some mid)

def ftsMergePairM (pos s j who pidx cap : Nat) (isRow0Root : Bool)
    (saveSib : Option (Nat × Nat)) (left right : Node) :
    OracleComp HashSpec (Node × Option Node) := do
  let cl := 2 * pidx
  let cr := 2 * pidx + 1
  let saveL := match saveSib with | some (sib, d) => if cl = sib then some d else none | none => none
  let saveR := match saveSib with | some (sib, d) => if cr = sib then some d else none | none => none
  let (gl, svL) ← ftsGuardWithSave pos s j who cl cap false saveL left
  let (gr, svR) ← ftsGuardWithSave pos s j who cr cap false saveR right
  let ans ← HashSpec.query (wireFtsNode pos s j who pidx gl gr)
  let out := if isRow0Root then merkleNodeOf ans else chainNodeOf ans
  pure (out, svL.or svR)

def ftsTermOwnerM (skSeed : BitVec 128) (pos who : Nat) (targetLeaf : Option Nat) (cw : Cw3) :
    OracleComp HashSpec (Node × Option (Node × Node × Node)) := do
  let p0 ← HashSpec.query (wireFtsPrf pos who 0 skSeed)
  let sd0 := seedNode (p0.extractLsb' 0 128)
  let sd1 := seedNode (p0.extractLsb' 128 128)
  let (g0, svL0) ← ftsGuardWithSave pos S_TERM 2 who 0 CAPS_TERM_2 true
    (if targetLeaf = some 0 then some (cw 2) else none) sd0
  let e0 := chainNodeOf (← HashSpec.query (wireFtsLeaf pos who 0 g0))
  let (g1, svL1) ← ftsGuardWithSave pos S_TERM 2 who 1 CAPS_TERM_2 true
    (if targetLeaf = some 1 then some (cw 2) else none) sd1
  let e1 := chainNodeOf (← HashSpec.query (wireFtsLeaf pos who 1 g1))
  let p1 ← HashSpec.query (wireFtsPrf pos who 1 skSeed)
  let sd2 := seedNode (p1.extractLsb' 0 128)
  let sd3 := seedNode (p1.extractLsb' 128 128)
  let (g2, svL2) ← ftsGuardWithSave pos S_TERM 2 who 2 CAPS_TERM_2 true
    (if targetLeaf = some 2 then some (cw 2) else none) sd2
  let e2 := chainNodeOf (← HashSpec.query (wireFtsLeaf pos who 2 g2))
  let (g3, svL3) ← ftsGuardWithSave pos S_TERM 2 who 3 CAPS_TERM_2 true
    (if targetLeaf = some 3 then some (cw 2) else none) sd3
  let e3 := chainNodeOf (← HashSpec.query (wireFtsLeaf pos who 3 g3))
  let save1 := targetLeaf.map fun tl => (tl ^^^ 1, cw 1)
  let (e4, sv1a) ← ftsMergePairM pos S_TERM 1 who 0 CAPS_TERM_1 false save1 e0 e1
  let (e5, sv1b) ← ftsMergePairM pos S_TERM 1 who 1 CAPS_TERM_1 false save1 e2 e3
  let save0 := targetLeaf.map fun tl => ((tl / 2) ^^^ 1, cw 0)
  let (root, sv0) ← ftsMergePairM pos S_TERM 0 who 0 CAPS_TERM_0 false save0 e4 e5
  let svL := ((svL0.or svL1).or svL2).or svL3
  let sv1 := sv1a.or sv1b
  match svL, sv1, sv0 with
  | some nL, some n1, some n0 => pure (root, some (nL, n1, n0))
  | _, _, _ => pure (root, none)

def ftsTermRowGo (skSeed : BitVec 128) (pos who15 x15 : Nat) (cw : Cw3) :
    Nat → List Node → Node × Node × Node → OracleComp HashSpec (List Node × (Node × Node × Node))
  | 0, acc, saved => pure (acc.reverse, saved)
  | rem + 1, acc, saved => do
      let who := W_FULL - (rem + 1)
      let (root, sv) ← ftsTermOwnerM skSeed pos who (if who = who15 then some x15 else none) cw
      let saved' := match sv with | some t => t | none => saved
      ftsTermRowGo skSeed pos who15 x15 cw rem (root :: acc) saved'

def ftsTermRowM (skSeed : BitVec 128) (pos who15 x15 : Nat) (cw : Cw3) :
    OracleComp HashSpec (List Node × (Node × Node × Node)) :=
  ftsTermRowGo skSeed pos who15 x15 cw W_FULL [] (0, 0, 0)

theorem chainComp_eq_ftsGuardChainM (pos s j who idx : Nat) (isTermLeaf : Bool) :
    ∀ start steps nd,
      chainComp (w0FtsGuard s j who idx) pos (if isTermLeaf then 1 else 0) start steps nd =
      ftsGuardChainM pos s j who idx isTermLeaf start steps nd := by
  intro start steps
  induction steps generalizing start with
  | zero => intro _; rfl
  | succ steps ih =>
    intro nd
    simp only [chainComp, ftsGuardChainM]
    have hq : ∀ (hp : 1 ≤ 1), mkQuery 1 hp (fun k =>
        match k with
        | 0 => BitVec.ofNat 64 (w0FtsGuard s j who idx + start * 2 ^ 32 + nodeHiBit nd * 2 ^ 40)
        | 1 => BitVec.ofNat 64 pos
        | 2 => nodeLo0 nd
        | 3 => nodeLo1 nd
        | _ => 0) = wireFtsGuard pos s j who idx start nd := by
      intro hp; apply mkQuery_congr; intro k _
      rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega with
        rfl | rfl | rfl | rfl | hk <;> [simp only [w0FtsGuard]; rfl; rfl; rfl; rfl]
    refine congr (congrArg Bind.bind (congrArg (fun q => liftM (OracleSpec.query q)) (hq _)))
      (funext fun ans => ?_)
    have hred : (if start < (if isTermLeaf then 1 else 0) then step1NodeOf ans else chainNodeOf ans) =
        ftsGuardRed isTermLeaf start ans := by
      unfold ftsGuardRed; cases isTermLeaf
      · simp
      · by_cases hs : start = 0 <;> simp [hs]
    rw [hred]
    exact ih (start + 1) _

theorem ftsGuardOptComp_eq_ftsGuardWithSave (pos s j who idx cap dVal : Nat)
    (isTermLeaf isSave : Bool) (nd : Node) :
    ftsGuardOptComp (w0FtsGuard s j who idx) pos (if isTermLeaf then 1 else 0) cap dVal isSave nd =
    ftsGuardWithSave pos s j who idx cap isTermLeaf (if isSave then some dVal else none) nd := by
  cases isSave <;> simp [ftsGuardOptComp, ftsGuardWithSave, chainComp_eq_ftsGuardChainM]

theorem pairQuery_eq_wireFtsNode (pos s j who pidx : Nat) (lt rt : Node) :
    pairQuery (w0FtsNode s j who pidx) pos lt rt = wireFtsNode pos s j who pidx lt rt := by
  apply mkQuery_congr; intro k _
  rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k by omega with
    rfl | rfl | rfl | rfl | rfl | rfl | hk <;> [simp only [w0FtsNode]; rfl; rfl; rfl; rfl; rfl; rfl]

theorem ftsGuardOpt_wire_spec
    (s_row j who idx pos cap dVal narrSlot : Nat)
    (isTermLeaf isSave : Bool) (nd : Node)
    (hs : s_row < 32) (hj : j < 8) (hwho : who < 512) (hidx : idx < 8)
    (hcap : cap < 256) (hd : dVal ≤ cap) (hslot : narrSlot < 180)
    (sp : Word) (hspLo : 0x10000 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO) (hspAl : sp.toNat % 8 = 0)
    (ms : MachineState) (hpc : ms.pc = SG_PC_fts_guard_opt) (hsp : ms.getReg .x2 = sp)
    (ha0 : ms.getReg .x10 = BitVec.ofNat 64 (w0FtsGuard s_row j who idx))
    (ha1 : ms.getReg .x11 = BitVec.ofNat 64 pos)
    (ha2 : ms.getReg .x12 = BitVec.ofNat 64 cap)
    (ha3 : ms.getReg .x13 = BitVec.ofNat 64 (if isSave then 1 else 0))
    (ha4 : ms.getReg .x14 = nodeLo0 nd)
    (ha5 : ms.getReg .x15 = nodeLo1 nd)
    (ha6 : ms.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd))
    (ha7 : ms.getReg .x17 = BitVec.ofNat 64 (if isTermLeaf then 1 else 0))
    (ht0 : ms.getReg .x5  = BitVec.ofNat 64 dVal)
    (ht1 : ms.getReg .x6  = BitVec.ofNat 64 narrSlot) :
    SimRun signImage ms
      (ftsGuardWithSave pos s_row j who idx cap isTermLeaf (if isSave then some dVal else none) nd)
      (60 + 28 * cap)
      (fun t res c =>
        t.pc = ms.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        (InStep1 nd → InStep1 res.1 ∧ ∀ m, res.2 = some m → InStep1 m) ∧
        (isTermLeaf = false → InChain nd → InChain res.1 ∧ ∀ m, res.2 = some m → InChain m) ∧
        RegsPreserved ftsGuardOptClob ms t ∧
        (if isSave then
          (∃ mid, res.2 = some mid ∧ NarrSlotAt t narrSlot mid) ∧
          MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220),
            (0x2000 + 32 * narrSlot, 0x2000 + 32 * narrSlot + 32), (sp.toNat - 48, sp.toNat)] ms t
         else
          res.2 = none ∧
          MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] ms t) ∧
        c.steps ≤ 60 + 28 * cap ∧
        c.cycles ≤ 60 + (30 + ORACLE_QUERY_RISCV_CYCLES) * cap ∧
        c.blocks = cap ∧
        c.calls = cap) := by
  have hw0 : w0FtsGuard s_row j who idx < 2 ^ 32 := by unfold w0FtsGuard TAG_FTS_GUARD; omega
  have hthr : (if isTermLeaf then 1 else 0) < 2 ^ 64 := by cases isTermLeaf <;> decide
  rw [← ftsGuardOptComp_eq_ftsGuardWithSave]
  have h := ftsGuardOpt_cycles_spec (w0FtsGuard s_row j who idx) pos (if isTermLeaf then 1 else 0)
    cap dVal narrSlot hw0 hcap hd hthr hslot isSave nd sp hspLo hspHi hspAl ms hpc hsp
    ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ht0 ht1
  refine h.conseq (le_refl _) ?_
  rintro t res c ⟨htpc, ht14, ht15, ht16, htS1, htCh, hregs, hmem, hst, hcyc, hblk, hcal⟩ _
  exact ⟨htpc, ht14, ht15, ht16, htS1, fun hf => htCh (by simp [hf]), hregs, hmem, hst, hcyc, hblk, hcal⟩


/-! ============================================================================
    SECTION 4: `ftsSignTermWords` (`0x1b7c#64`, `245` insns) & Symbolic Blocks
    ============================================================================ -/

def ftsSignTermWords : List (BitVec 32) := [
  0x00000a13#32, 0x001a7293#32, 0x08029463#32, 0x001a5313#32, 0x00200293#32, 0x00899393#32, 0x0072e2b3#32, 0x01431393#32,
  0x0072e2b3#32, 0x00001337#32, 0x00533023#32, 0x00433423#32, 0x01003383#32, 0x01803e03#32, 0x00733823#32, 0x01c33c23#32,
  0x02033023#32, 0x02033423#32, 0x02033823#32, 0x02033c23#32, 0x00030513#32, 0x04000593#32, 0x00001637#32, 0x20060613#32,
  0x00000293#32, 0x00000073#32, 0x00063703#32, 0x00863783#32, 0x00000813#32, 0x01063383#32, 0x01863e03#32, 0x00002337#32,
  0x80030313#32, 0x00733023#32, 0x01c33423#32, 0x0180006f#32, 0x00002337#32, 0x80030313#32, 0x00033703#32, 0x00833783#32,
  0x00000813#32, 0x0099c3b3#32, 0x008a4e33#32, 0x01c3e3b3#32, 0x0013b693#32, 0x01095293#32, 0x0ff2f293#32, 0x00400313#32,
  0x00005537#32, 0x00350513#32, 0x01099393#32, 0x00756533#32, 0x01aa1393#32, 0x00756533#32, 0x00020593#32, 0x00b00613#32,
  0x00100893#32, 0xe39ff0ef#32, 0x00001337#32, 0x00500293#32, 0x00899393#32, 0x0072e2b3#32, 0x014a1393#32, 0x0072e2b3#32,
  0x02881393#32, 0x0072e2b3#32, 0x00533023#32, 0x00433423#32, 0x00e33823#32, 0x00f33c23#32, 0x02033023#32, 0x02033423#32,
  0x02033823#32, 0x02033c23#32, 0x00030513#32, 0x04000593#32, 0x00001637#32, 0x20060613#32, 0x00000293#32, 0x00000073#32,
  0x07900513#32, 0x08600593#32, 0xebcff0ef#32, 0x005a1293#32, 0x00001337#32, 0x40030313#32, 0x006282b3#32, 0x00e2b023#32,
  0x00f2b423#32, 0x0102b823#32, 0x001a0a13#32, 0x00400293#32, 0xe85a6ae3#32, 0x00000a13#32, 0x001a1a93#32, 0x005a9293#32,
  0x00001337#32, 0x40030313#32, 0x006282b3#32, 0x0002b703#32, 0x0082b783#32, 0x0102b803#32, 0x00144393#32, 0x0153c3b3#32,
  0x0099ce33#32, 0x01c3e3b3#32, 0x0013b693#32, 0x00895293#32, 0x0ff2f293#32, 0x00500313#32, 0x00003537#32, 0x00350513#32,
  0x01099393#32, 0x00756533#32, 0x01aa9393#32, 0x00756533#32, 0x00020593#32, 0x00700613#32, 0x00000893#32, 0xd41ff0ef#32,
  0x00070c13#32, 0x00078c93#32, 0x00080d13#32, 0x001a8a93#32, 0x005a9293#32, 0x00001337#32, 0x40030313#32, 0x006282b3#32,
  0x0002b703#32, 0x0082b783#32, 0x0102b803#32, 0x00144393#32, 0x0153c3b3#32, 0x0099ce33#32, 0x01c3e3b3#32, 0x0013b693#32,
  0x00895293#32, 0x0ff2f293#32, 0x00500313#32, 0x00003537#32, 0x00350513#32, 0x01099393#32, 0x00756533#32, 0x01aa9393#32,
  0x00756533#32, 0x00020593#32, 0x00700613#32, 0x00000893#32, 0xccdff0ef#32, 0x00070e13#32, 0x00078e93#32, 0x00080f13#32,
  0x000c0713#32, 0x000c8793#32, 0x000d0813#32, 0x00003537#32, 0x00450513#32, 0x01899293#32, 0x00556533#32, 0x024a1293#32,
  0x00556533#32, 0x00020593#32, 0xe74ff0ef#32, 0x07900513#32, 0x08600593#32, 0xd70ff0ef#32, 0x004a0293#32, 0x00529293#32,
  0x00001337#32, 0x40030313#32, 0x006282b3#32, 0x00e2b023#32, 0x00f2b423#32, 0x0102b823#32, 0x001a0a13#32, 0x00200293#32,
  0xea5a6ce3#32, 0x000012b7#32, 0x48028293#32, 0x0002b703#32, 0x0082b783#32, 0x0102b803#32, 0x00145393#32, 0x0013c393#32,
  0x0099ce33#32, 0x01c3e3b3#32, 0x0013b693#32, 0x0ff97293#32, 0x00600313#32, 0x00001537#32, 0x00350513#32, 0x01099393#32,
  0x00756533#32, 0x00020593#32, 0x00700613#32, 0x00000893#32, 0xc0dff0ef#32, 0x00070c13#32, 0x00078c93#32, 0x00080d13#32,
  0x000012b7#32, 0x4a028293#32, 0x0002b703#32, 0x0082b783#32, 0x0102b803#32, 0x00145393#32, 0x0013c393#32, 0x0013c393#32,
  0x0099ce33#32, 0x01c3e3b3#32, 0x0013b693#32, 0x0ff97293#32, 0x00600313#32, 0x04001537#32, 0x00350513#32, 0x01099393#32,
  0x00756533#32, 0x00020593#32, 0x00700613#32, 0x00000893#32, 0xbadff0ef#32, 0x00070e13#32, 0x00078e93#32, 0x00080f13#32,
  0x000c0713#32, 0x000c8793#32, 0x000d0813#32, 0x00001537#32, 0x00450513#32, 0x01899293#32, 0x00556533#32, 0x00020593#32,
  0xd5cff0ef#32, 0x07900513#32, 0x08600593#32, 0xc58ff0ef#32, 0x00599293#32, 0x00008337#32, 0x006282b3#32, 0x00e2b023#32,
  0x00f2b423#32, 0x0102b823#32, 0x00198993#32, 0x20000293#32, 0xc259e8e3#32
]


section
set_option maxRecDepth 800000

private theorem ftsSignTermWords_eq : ftsSignTermWords = (SG_CODE_fts_sign_all.drop 32).take 245 := rfl

private theorem ftsSignTermWords_len : ftsSignTermWords.length = 245 := rfl

private theorem sgCodeLen : SG_CODE_fts_sign_all.length = 656 := rfl

theorem codeAt_ftsSignTerm : CodeAt signImage 0x1b7c#64 ftsSignTermWords := by
  have h := CodeAt.sub codeAt_SG_fts_sign_all 32 245 (by rw [sgCodeLen]; omega)
  have hpc : SG_PC_fts_sign_all + BitVec.ofNat 64 (4 * 32) = 0x1b7c#64 := rfl
  rwa [hpc, ← ftsSignTermWords_eq] at h

end

private theorem tm_code_sub {lo len : Nat} (hle : lo + len ≤ 245) :
    CodeAt signImage (BitVec.ofNat 64 (0x1b7c + 4 * lo)) ((ftsSignTermWords.drop lo).take len) := by
  have h := CodeAt.sub codeAt_ftsSignTerm lo len (by rw [ftsSignTermWords_len]; omega)
  have hpc : (0x1b7c#64 : Word) + BitVec.ofNat 64 (4 * lo) = BitVec.ofNat 64 (0x1b7c + 4 * lo) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, show (0x1b7c#64 : Word).toNat = 0x1b7c from rfl,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    omega
  simpa [hpc] using h

private theorem tm_jal_ra_at {lo : Nat} {w : BitVec 32} {off : BitVec 21}
    (hle : lo + 1 ≤ 245) (hw : (ftsSignTermWords.drop lo).take 1 = [w])
    (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1b7c + 4 * lo)) :
    Steps signImage s 1 1 ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hsub := tm_code_sub (lo := lo) (len := 1) hle
  rw [hw] at hsub
  exact Steps.of_jal_ra (by rw [CodeAt.fetch_at hsub 0 w rfl s (by simpa [BitVec.add_zero] using hpc), hd])

private theorem tm_ecall_at {lo : Nat} (hle : lo + 1 ≤ 245)
    (hw : (ftsSignTermWords.drop lo).take 1 = [0x00000073#32])
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1b7c + 4 * lo)) :
    fetch signImage s = some (.base .ECALL) := by
  have hsub := tm_code_sub (lo := lo) (len := 1) hle
  rw [hw] at hsub
  rw [CodeAt.fetch_at hsub 0 0x00000073#32 rfl s (by simpa [BitVec.add_zero] using hpc), decode_ecall]

def tmInnerClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

def tmLeafClob : List Reg := .x20 :: tmInnerClob

def tmJ1InnerClob : List Reg := [.x21, .x24, .x25, .x26] ++ tmInnerClob

def tmPairClob : List Reg := .x20 :: tmJ1InnerClob

def tmClob : List Reg := .x19 :: tmPairClob

private def tmBlkInit4         : List (BitVec 32) := (ftsSignTermWords.drop 0).take 1
private def tmBlkChkPrf        : List (BitVec 32) := (ftsSignTermWords.drop 1).take 2
private def tmBlkPrfPre        : List (BitVec 32) := (ftsSignTermWords.drop 3).take 22
private def tmBlkPrfPost       : List (BitVec 32) := (ftsSignTermWords.drop 26).take 10
private def tmBlkPrfCached     : List (BitVec 32) := (ftsSignTermWords.drop 36).take 5
private def tmBlkLeafGuardPre  : List (BitVec 32) := (ftsSignTermWords.drop 41).take 16
private def tmBlkLeafHashPre   : List (BitVec 32) := (ftsSignTermWords.drop 58).take 21
private def tmBlkLeafHoutArgs  : List (BitVec 32) := (ftsSignTermWords.drop 80).take 2
private def tmBlkLeafStoreLoop : List (BitVec 32) := (ftsSignTermWords.drop 83).take 10
private def tmBlkInit4_1       : List (BitVec 32) := (ftsSignTermWords.drop 93).take 1
private def tmBlkJ1LeftPre     : List (BitVec 32) := (ftsSignTermWords.drop 94).take 25
private def tmBlkJ1RightPre    : List (BitVec 32) := (ftsSignTermWords.drop 120).take 28
private def tmBlkJ1PairPre     : List (BitVec 32) := (ftsSignTermWords.drop 149).take 13
private def tmBlkJ1HoutArgs    : List (BitVec 32) := (ftsSignTermWords.drop 163).take 2
private def tmBlkJ1StoreLoop   : List (BitVec 32) := (ftsSignTermWords.drop 166).take 11
private def tmBlkJ0LeftPre     : List (BitVec 32) := (ftsSignTermWords.drop 177).take 19
private def tmBlkJ0RightPre    : List (BitVec 32) := (ftsSignTermWords.drop 197).take 23
private def tmBlkJ0PairPre     : List (BitVec 32) := (ftsSignTermWords.drop 221).take 11
private def tmBlkJ0HoutArgs    : List (BitVec 32) := (ftsSignTermWords.drop 233).take 2
private def tmBlkJ0StoreLoop   : List (BitVec 32) := (ftsSignTermWords.drop 236).take 9

set_option maxRecDepth 100000 in shrincs_block tmSymInit4         := symRun {} tmBlkInit4         0x1b7c#64 2
set_option maxRecDepth 100000 in shrincs_block tmSymChkPrf        := symRun {} tmBlkChkPrf        0x1b80#64 4
set_option maxRecDepth 100000 in shrincs_block tmSymPrfPre        := symRun {} tmBlkPrfPre        0x1b88#64 24
set_option maxRecDepth 100000 in shrincs_block tmSymPrfPost       := symRun {} tmBlkPrfPost       0x1be4#64 12
set_option maxRecDepth 100000 in shrincs_block tmSymPrfCached     := symRun {} tmBlkPrfCached     0x1c0c#64 8
set_option maxRecDepth 100000 in shrincs_block tmSymLeafGuardPre  := symRun {} tmBlkLeafGuardPre  0x1c20#64 18
set_option maxRecDepth 100000 in shrincs_block tmSymLeafHashPre   := symRun {} tmBlkLeafHashPre   0x1c64#64 24
set_option maxRecDepth 100000 in shrincs_block tmSymLeafHoutArgs  := symRun {} tmBlkLeafHoutArgs  0x1cbc#64 4
set_option maxRecDepth 100000 in shrincs_block tmSymLeafStoreLoop := symRun {} tmBlkLeafStoreLoop 0x1cc8#64 12
set_option maxRecDepth 100000 in shrincs_block tmSymInit4_1       := symRun {} tmBlkInit4_1       0x1cf0#64 2
set_option maxRecDepth 100000 in shrincs_block tmSymJ1LeftPre     := symRun {} tmBlkJ1LeftPre     0x1cf4#64 28
set_option maxRecDepth 100000 in shrincs_block tmSymJ1RightPre    := symRun {} tmBlkJ1RightPre    0x1d5c#64 30
set_option maxRecDepth 100000 in shrincs_block tmSymJ1PairPre     := symRun {} tmBlkJ1PairPre     0x1dd0#64 16
set_option maxRecDepth 100000 in shrincs_block tmSymJ1HoutArgs    := symRun {} tmBlkJ1HoutArgs    0x1e08#64 4
set_option maxRecDepth 100000 in shrincs_block tmSymJ1StoreLoop   := symRun {} tmBlkJ1StoreLoop   0x1e14#64 14
set_option maxRecDepth 100000 in shrincs_block tmSymJ0LeftPre     := symRun {} tmBlkJ0LeftPre     0x1e40#64 22
set_option maxRecDepth 100000 in shrincs_block tmSymJ0RightPre    := symRun {} tmBlkJ0RightPre    0x1e90#64 26
set_option maxRecDepth 100000 in shrincs_block tmSymJ0PairPre     := symRun {} tmBlkJ0PairPre     0x1ef0#64 14
set_option maxRecDepth 100000 in shrincs_block tmSymJ0HoutArgs    := symRun {} tmBlkJ0HoutArgs    0x1f20#64 4
set_option maxRecDepth 100000 in shrincs_block tmSymJ0StoreLoop   := symRun {} tmBlkJ0StoreLoop   0x1f2c#64 12

private theorem tmPresInit4         : regFilePreserved tmLeafClob  tmSymInit4.res.st.regs         = true := rfl
private theorem tmPresChkPrf        : regFilePreserved tmInnerClob tmSymChkPrf.res.st.regs        = true := rfl
private theorem tmPresPrfPre        : regFilePreserved tmInnerClob tmSymPrfPre.res.st.regs        = true := rfl
private theorem tmPresPrfPost       : regFilePreserved tmInnerClob tmSymPrfPost.res.st.regs       = true := rfl
private theorem tmPresPrfCached     : regFilePreserved tmInnerClob tmSymPrfCached.res.st.regs     = true := rfl
private theorem tmPresLeafGuardPre  : regFilePreserved tmInnerClob tmSymLeafGuardPre.res.st.regs  = true := rfl
private theorem tmPresLeafHashPre   : regFilePreserved tmInnerClob tmSymLeafHashPre.res.st.regs   = true := rfl
private theorem tmPresLeafHoutArgs  : regFilePreserved tmInnerClob tmSymLeafHoutArgs.res.st.regs  = true := rfl
private theorem tmPresLeafStoreLoop : regFilePreserved tmLeafClob  tmSymLeafStoreLoop.res.st.regs = true := rfl
private theorem tmPresInit4_1       : regFilePreserved tmLeafClob  tmSymInit4_1.res.st.regs       = true := rfl
private theorem tmPresJ1LeftPre     : regFilePreserved tmJ1InnerClob tmSymJ1LeftPre.res.st.regs   = true := rfl
private theorem tmPresJ1RightPre    : regFilePreserved tmJ1InnerClob tmSymJ1RightPre.res.st.regs  = true := rfl
private theorem tmPresJ1PairPre     : regFilePreserved tmInnerClob   tmSymJ1PairPre.res.st.regs   = true := rfl
private theorem tmPresJ1HoutArgs    : regFilePreserved tmInnerClob   tmSymJ1HoutArgs.res.st.regs  = true := rfl
private theorem tmPresJ1StoreLoop   : regFilePreserved tmLeafClob    tmSymJ1StoreLoop.res.st.regs = true := rfl
private theorem tmPresJ0LeftPre     : regFilePreserved tmInnerClob   tmSymJ0LeftPre.res.st.regs   = true := rfl
private theorem tmPresJ0RightPre    : regFilePreserved tmJ1InnerClob tmSymJ0RightPre.res.st.regs  = true := rfl
private theorem tmPresJ0PairPre     : regFilePreserved tmInnerClob tmSymJ0PairPre.res.st.regs     = true := rfl
private theorem tmPresJ0HoutArgs    : regFilePreserved tmInnerClob tmSymJ0HoutArgs.res.st.regs    = true := rfl
private theorem tmPresJ0StoreLoop   : regFilePreserved tmClob      tmSymJ0StoreLoop.res.st.regs   = true := rfl

private theorem tmNilInit4         : tmSymInit4.res.st.mem         = [] := rfl
private theorem tmNilChkPrf        : tmSymChkPrf.res.st.mem        = [] := rfl
private theorem tmNilPrfCached     : tmSymPrfCached.res.st.mem     = [] := rfl
private theorem tmNilLeafGuardPre  : tmSymLeafGuardPre.res.st.mem  = [] := rfl
private theorem tmNilLeafHoutArgs  : tmSymLeafHoutArgs.res.st.mem  = [] := rfl
private theorem tmNilInit4_1       : tmSymInit4_1.res.st.mem       = [] := rfl
private theorem tmNilJ1LeftPre     : tmSymJ1LeftPre.res.st.mem     = [] := rfl
private theorem tmNilJ1RightPre    : tmSymJ1RightPre.res.st.mem    = [] := rfl
private theorem tmNilJ1PairPre     : tmSymJ1PairPre.res.st.mem     = [] := rfl
private theorem tmNilJ1HoutArgs    : tmSymJ1HoutArgs.res.st.mem    = [] := rfl
private theorem tmNilJ0LeftPre     : tmSymJ0LeftPre.res.st.mem     = [] := rfl
private theorem tmNilJ0RightPre    : tmSymJ0RightPre.res.st.mem    = [] := rfl
private theorem tmNilJ0PairPre     : tmSymJ0PairPre.res.st.mem     = [] := rfl
private theorem tmNilJ0HoutArgs    : tmSymJ0HoutArgs.res.st.mem    = [] := rfl

/-! ============================================================================
    SECTION 5: Terminal Row Refinements (`tmPrfStep_spec` .. `ftsTermRow_spec`)
    ============================================================================ -/

theorem seedNode_parts (sd : BitVec 128) :
    nodeLo0 (seedNode sd) = sd.extractLsb' 0 64 ∧
    nodeLo1 (seedNode sd) = sd.extractLsb' 64 64 ∧
    BitVec.ofNat 64 (nodeHiBit (seedNode sd)) = 0#64 := by
  have h : seedNode sd = sd.zeroExtend 129 := by
    unfold seedNode mkNode
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_append, BitVec.zeroExtend]
    by_cases hlt : i < 128
    · simp [hlt, show i < 129 by omega]
    · have : i = 128 := by omega
      subst this; simp [BitVec.ofBool]
  rw [h]; exact seedNode_regs sd

private theorem simRun_hash_one {image : Image} {s : MachineState} {q : Query}
    (hf : fetch image s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 0#64)
    (hv : hashArgumentsValid s = true) (hq : hashInput s = q) (hb : q.blocks = 1) :
    SimRun image s (HashSpec.query q) 1
      (fun u a c => u = writeHash s a ∧
        c.steps ≤ 1 ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1) :=
  (SimRun.of_hash hf ht0 hv hq).conseq (le_refl _) fun u a c ⟨hu, hc⟩ _ =>
    ⟨hu, by simp [hc], by simp [hc, hb], by rw [hc, hb], by rw [hc]⟩

theorem simRun_map_cost {image : Image} {s : MachineState} {α β : Type}
    {ideal : OracleComp HashSpec α} {f : α → β}
    {m y b k : Nat} {P : MachineState → α → Prop} {Q : MachineState → β → Prop}
    (hr : SimRun image s ideal m
      (fun t a c => P t a ∧ c.steps ≤ m ∧ c.cycles ≤ y ∧ c.blocks = b ∧ c.calls = k))
    (hf : ∀ t a, P t a → Q t (f a)) :
    SimRun image s (do let a ← ideal; pure (f a)) m
      (fun t res c => Q t res ∧ c.steps ≤ m ∧ c.cycles ≤ y ∧ c.blocks = b ∧ c.calls = k) := by
  refine (simRun_bind_cost hr (m₂ := 0) (y₂ := 0) (b₂ := 0) (k₂ := 0) (Q := Q)
    (fun t a hp => (SimRun.of_steps_val (f a) (Steps.refl t)).conseq (le_refl _)
      (by rintro _ _ c' ⟨rfl, rfl, hc'⟩ _; exact ⟨hf _ a hp, by simp [hc'], by simp [hc'], by simp [hc'], by simp [hc']⟩))).conseq
    (le_refl _) ?_
  rintro t res c ⟨hq, hs, hy, hb, hk⟩ _
  exact ⟨hq, by omega, by omega, by simpa using hb, by simpa using hk⟩

theorem simRun_of_steps_val_post {image : Image} {s u : MachineState} {α : Type} (v : α)
    {k cyc : Nat} (hs : Steps image s k cyc u) {Q : MachineState → α → Prop} (hq : Q u v) :
    SimRun image s (pure v) k (fun t res c => Q t res ∧ c.steps ≤ k ∧ c.cycles ≤ cyc ∧ c.blocks = 0 ∧ c.calls = 0) :=
  (SimRun.of_steps_val v hs).conseq (le_refl _)
    (by rintro _ _ c' ⟨rfl, rfl, hc'⟩ _; exact ⟨hq, by simp [hc'], by simp [hc'], by simp [hc'], by simp [hc']⟩)

private theorem bv_ebuf_off_eq (idx off : Nat) (hidx : idx < 16) (hoff : off ≤ 16) :
    (BitVec.ofNat 64 idx <<< 5) + BitVec.ofNat 64 (5120 + off) = ebufAddr idx + BitVec.ofNat 64 off := by
  unfold ebufAddr; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : idx * 2 ^ 5 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 5120 + off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 0x1400 + 32 * idx < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
  omega

theorem inStep1_seedNode (sd : BitVec 128) : InStep1 (seedNode sd) := by
  unfold InStep1 M_STEP1 STEP1_HI STEP1_LO_BITS seedNode mkNode
  have hlt := sd.isLt
  rw [BitVec.toNat_append]
  simp; omega

private theorem bv_and_one_eq {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n &&& 1#64) = BitVec.ofNat 64 (n % 2) := by
  simpa using bv_and_mask_ofNat hn (k := 1) (show (1#64 : Word) = BitVec.ofNat 64 (2 ^ 1 - 1) from rfl) (by decide)

private theorem w0FtsPrf_bv (who pair : Nat) (hwho : who < 512) (hpair : pair < 2) :
    (((BitVec.ofNat 64 TAG_FTS_PRF ||| (BitVec.ofNat 64 who <<< 8)) |||
      (BitVec.ofNat 64 pair <<< 20))) =
    BitVec.ofNat 64 (TAG_FTS_PRF + who * 2 ^ 8 + pair * 2 ^ 20) := by
  have htag : TAG_FTS_PRF = 2 := rfl
  have hp8 : (2 : Nat) ^ 8 = 256 := rfl
  have hp20 : (2 : Nat) ^ 20 = 1048576 := rfl
  have hp64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  simp only [htag]
  rw [bv_or_shift_eq_add (by decide) (by decide) (by omega)]
  rw [bv_or_shift_eq_add (by omega) (by decide) (by omega)]

def tmLeafM (pos who leaf : Nat) (saveD : Option Nat) (sd : Node) :
    OracleComp HashSpec (Node × Option Node) := do
  let (g, sv) ← ftsGuardWithSave pos S_TERM 2 who leaf CAPS_TERM_2 true saveD sd
  let ans ← HashSpec.query (wireFtsLeaf pos who leaf g)
  pure (chainNodeOf ans, sv)

theorem ftsTermOwnerM_eq_flat (skSeed : BitVec 128) (pos who : Nat) (targetLeaf : Option Nat) (cw : Cw3) :
    ftsTermOwnerM skSeed pos who targetLeaf cw = (do
      let p0 ← HashSpec.query (wireFtsPrf pos who 0 skSeed)
      let (e0, svL0) ← tmLeafM pos who 0 (if targetLeaf = some 0 then some (cw 2) else none)
        (seedNode (p0.extractLsb' 0 128))
      let (e1, svL1) ← tmLeafM pos who 1 (if targetLeaf = some 1 then some (cw 2) else none)
        (seedNode (p0.extractLsb' 128 128))
      let p1 ← HashSpec.query (wireFtsPrf pos who 1 skSeed)
      let (e2, svL2) ← tmLeafM pos who 2 (if targetLeaf = some 2 then some (cw 2) else none)
        (seedNode (p1.extractLsb' 0 128))
      let (e3, svL3) ← tmLeafM pos who 3 (if targetLeaf = some 3 then some (cw 2) else none)
        (seedNode (p1.extractLsb' 128 128))
      let save1 := targetLeaf.map fun tl => (tl ^^^ 1, cw 1)
      let (e4, sv1a) ← ftsMergePairM pos S_TERM 1 who 0 CAPS_TERM_1 false save1 e0 e1
      let (e5, sv1b) ← ftsMergePairM pos S_TERM 1 who 1 CAPS_TERM_1 false save1 e2 e3
      let save0 := targetLeaf.map fun tl => ((tl / 2) ^^^ 1, cw 0)
      let (root, sv0) ← ftsMergePairM pos S_TERM 0 who 0 CAPS_TERM_0 false save0 e4 e5
      let svL := ((svL0.or svL1).or svL2).or svL3
      let sv1 := sv1a.or sv1b
      match svL, sv1, sv0 with
      | some nL, some n1, some n0 => pure (root, some (nL, n1, n0))
      | _, _, _ => pure (root, none)) := by
  simp only [ftsTermOwnerM, tmLeafM, bind_assoc, pure_bind]

def tmMemRanges (spT : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600), (0x1800, 0x1820),
   (0x2080, 0x20E0), (0x8000, 0x10000), (spT.toNat - 48, spT.toNat)]

private theorem tmCachedLoad_steps
    (leaf : Nat) (hlf : leaf < 4) (hodd : leaf % 2 = 1) (cached : BitVec 128)
    (s : MachineState) (hpc : s.pc = 0x1b80#64)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 leaf)
    (hca0 : s.getMem ADDR_PRF_CACHE = cached.extractLsb' 0 64)
    (hca1 : s.getMem (ADDR_PRF_CACHE + 8#64) = cached.extractLsb' 64 64) :
    ∃ t, Steps signImage s 7 7 t ∧
      t.pc = 0x1c20#64 ∧
      t.getReg .x14 = nodeLo0 (seedNode cached) ∧
      t.getReg .x15 = nodeLo1 (seedNode cached) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (seedNode cached)) ∧
      RegsPreserved tmInnerClob s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hsub0 : CodeAt signImage 0x1b80#64 tmBlkChkPrf := tm_code_sub (lo := 1) (len := 2) (by decide)
  have hst0 := symRun_sound tmSymChkPrf hsub0 s hpc trivial
  set u1 := tmSymChkPrf.res.st.toState s (tmSymChkPrf.res.pc.eval s) with hu1
  have hu1pc : u1.pc = 0x1c0c#64 := by
    simp only [hu1, SymState.toState_pc, tmSymChkPrf.res, E.eval, CmpOp.eval, BinOp.eval, hx20,
      bv_and_one_eq (by omega : leaf < 2 ^ 64), hodd]
    decide
  have hregs01 : RegsPreserved tmInnerClob s u1 := SymState.regsPreserved tmPresChkPrf s _
  have hmem01 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil tmNilChkPrf s _
  have hsub1 : CodeAt signImage 0x1c0c#64 tmBlkPrfCached := tm_code_sub (lo := 36) (len := 5) (by decide)
  have hobl1 : tmSymPrfCached.res.obligs u1 := by
    simp only [Result.obligs, tmSymPrfCached.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      accessValid, rangeValid, MEMORY_BYTES] <;> decide
  have hst1 := symRun_sound tmSymPrfCached hsub1 u1 hu1pc hobl1
  set t := tmSymPrfCached.res.st.toState u1 (tmSymPrfCached.res.pc.eval u1) with ht
  have hsr := seedNode_parts cached
  have hca0' : s.getMem 6144#64 = cached.extractLsb' 0 64 := hca0
  have hca1' : s.getMem 6152#64 = cached.extractLsb' 64 64 := by
    simpa [ADDR_PRF_CACHE, show (0x1800#64 + 8#64 : Word) = 6152#64 from rfl] using hca1
  have hmem12 : ∀ a, t.getMem a = u1.getMem a := SymState.memEq_of_nil tmNilPrfCached u1 _
  have hregs12 : RegsPreserved tmInnerClob u1 t := SymState.regsPreserved tmPresPrfCached u1 _
  have hstAll : Steps signImage s 7 7 t := Steps.of_eq (hst0.trans hst1) rfl rfl
  refine ⟨t, hstAll, ?_, ?_, ?_, ?_,
    hregs01.trans hregs12 (fun _ h => h) (fun _ h => h), fun a => (hmem12 a).trans (hmem01 a)⟩
  · simp only [ht, SymState.toState_pc, tmSymPrfCached.res, E.eval]
  · simp only [ht, SymState.toState_getReg, tmSymPrfCached.res, RegFile.get, E.eval]
    rw [hmem01, hca0', hsr.1]
  · simp only [ht, SymState.toState_getReg, tmSymPrfCached.res, RegFile.get, E.eval, BinOp.eval,
      show (6144#64 + 8#64 : Word) = 6152#64 from rfl]
    rw [hmem01, hca1', hsr.2.1]
  · simp only [ht, SymState.toState_getReg, tmSymPrfCached.res, RegFile.get, E.eval]
    exact hsr.2.2.symm

private theorem tmPrfStep_spec
    (skSeed : BitVec 128) (pos who leaf : Nat)
    (hpos : pos < 2 ^ 37) (hwho : who < 512) (hlf : leaf < 4) (heven : leaf % 2 = 0)
    (s : MachineState) (hpc : s.pc = 0x1b80#64)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 pos)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 who)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 leaf)
    (hsk : SkSeedAt s skSeed) :
    SimRun signImage s (HashSpec.query (wireFtsPrf pos who (leaf / 2) skSeed)) 35
      (fun t p c =>
        (t.pc = 0x1c20#64 ∧
         t.getReg .x14 = nodeLo0 (seedNode (p.extractLsb' 0 128)) ∧
         t.getReg .x15 = nodeLo1 (seedNode (p.extractLsb' 0 128)) ∧
         t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (seedNode (p.extractLsb' 0 128))) ∧
         t.getMem ADDR_PRF_CACHE = (p.extractLsb' 128 128).extractLsb' 0 64 ∧
         t.getMem (ADDR_PRF_CACHE + 8#64) = (p.extractLsb' 128 128).extractLsb' 64 64 ∧
         RegsPreserved tmInnerClob s t ∧
         MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1800, 0x1820)] s t) ∧
        c.steps ≤ 35 ∧ c.cycles ≤ 35 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1) := by
  have hsub0 : CodeAt signImage 0x1b80#64 tmBlkChkPrf := tm_code_sub (lo := 1) (len := 2) (by decide)
  have hst0 := symRun_sound tmSymChkPrf hsub0 s hpc trivial
  set u1 := tmSymChkPrf.res.st.toState s (tmSymChkPrf.res.pc.eval s) with hu1
  have hu1pc : u1.pc = 0x1b88#64 := by
    simp only [hu1, SymState.toState_pc, tmSymChkPrf.res, E.eval, CmpOp.eval, BinOp.eval, hx20,
      bv_and_one_eq (by omega : leaf < 2 ^ 64), heven]
    decide
  have hregs01 : RegsPreserved tmInnerClob s u1 := SymState.regsPreserved tmPresChkPrf s _
  have hmem01 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil tmNilChkPrf s _
  have hu1_4 : u1.getReg .x4 = BitVec.ofNat 64 pos := (hregs01 .x4 (by unfold tmInnerClob; decide)).trans hx4
  have hu1_19 : u1.getReg .x19 = BitVec.ofNat 64 who := (hregs01 .x19 (by unfold tmInnerClob; decide)).trans hx19
  have hu1_20 : u1.getReg .x20 = BitVec.ofNat 64 leaf := (hregs01 .x20 (by unfold tmInnerClob; decide)).trans hx20
  have hsub1 : CodeAt signImage 0x1b88#64 tmBlkPrfPre := tm_code_sub (lo := 3) (len := 22) (by decide)
  have hobl1 : tmSymPrfPre.res.obligs u1 := by
    simp only [Result.obligs, tmSymPrfPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      accessValid, rangeValid, MEMORY_BYTES] <;> decide
  have hst1 := symRun_sound tmSymPrfPre hsub1 u1 hu1pc hobl1
  set u2 := tmSymPrfPre.res.st.toState u1 (tmSymPrfPre.res.pc.eval u1) with hu2
  have hu2pc : u2.pc = 0x1be0#64 := by simp only [hu2, SymState.toState_pc, tmSymPrfPre.res, E.eval]
  have hregs12 : RegsPreserved tmInnerClob u1 u2 := SymState.regsPreserved tmPresPrfPre u1 _
  have hregs02 : RegsPreserved tmInnerClob s u2 := hregs01.trans hregs12 (fun _ h => h) (fun _ h => h)
  have hmem12 : MemEqOutside [(0x1000, 0x1040)] u1 u2 := SymState.memEqOutside u1 _ (by
    intro kv hkv addr had
    have hdisj := had (0x1000, 0x1040) List.mem_cons_self
    simp only [tmSymPrfPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval]; intro heq; have h := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at h; omega))
  have hf_ec := tm_ecall_at (lo := 25) (by decide) (by decide) u2 hu2pc
  have hu2_5 : u2.getReg .x5 = 0#64 := by simp only [hu2, SymState.toState_getReg, tmSymPrfPre.res, RegFile.get, E.eval]
  have hu2_10 : u2.getReg .x10 = ADDR_HBUF := by
    simp only [hu2, SymState.toState_getReg, tmSymPrfPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hu2_11 : u2.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by
    simp only [hu2, SymState.toState_getReg, tmSymPrfPre.res, RegFile.get, E.eval]
  have hu2_12 : u2.getReg .x12 = ADDR_HOUT := by
    simp only [hu2, SymState.toState_getReg, tmSymPrfPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hhv : hashArgumentsValid u2 = true :=
    hashArgumentsValid_of u2 ADDR_HBUF ADDR_HOUT 1 hu2_10 hu2_11 hu2_12 (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hsk0 : s.getMem 16#64 = bv128Word skSeed 0 := hsk.1
  have hsk1 : s.getMem 24#64 = bv128Word skSeed 1 := hsk.2
  have hq : hashInput u2 = wireFtsPrf pos who (leaf / 2) skSeed := by
    rw [hashInput_eq_mkQuery u2 ADDR_HBUF 1 (by decide) hu2_10 hu2_11 (by decide) (by decide)]
    apply mkQuery_congr; intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [hu2, tmSymPrfPre.res, SymState.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
          ADDR_HBUF, hu1_4, hu1_19, hu1_20, hmem01,
          show (0x1000#64 + BitVec.ofNat 64 (8 * 0) : Word) = 4096#64 from rfl,
          show (0x1000#64 + BitVec.ofNat 64 (8 * 1) : Word) = 4104#64 from rfl,
          show (0x1000#64 + BitVec.ofNat 64 (8 * 2) : Word) = 4112#64 from rfl,
          show (0x1000#64 + BitVec.ofNat 64 (8 * 3) : Word) = 4120#64 from rfl,
          show (0x1000#64 + BitVec.ofNat 64 (8 * 4) : Word) = 4128#64 from rfl,
          show (0x1000#64 + BitVec.ofNat 64 (8 * 5) : Word) = 4136#64 from rfl,
          show (0x1000#64 + BitVec.ofNat 64 (8 * 6) : Word) = 4144#64 from rfl,
          show (0x1000#64 + BitVec.ofNat 64 (8 * 7) : Word) = 4152#64 from rfl]
       repeat' first | rw [ite_true] | rw [if_pos rfl] | rw [if_neg (by decide)])
    · simp only [show (8#64 : Word).toNat % 64 = 8 from rfl,
        show (1#64 : Word).toNat % 64 = 1 from rfl,
        show (20#64 : Word).toNat % 64 = 20 from rfl,
        bv_shr_ofNat (by omega : leaf < 2 ^ 64),
        show (2 : Nat) ^ 1 = 2 from rfl, show (2#64 : Word) = BitVec.ofNat 64 TAG_FTS_PRF from rfl]
      exact w0FtsPrf_bv who (leaf / 2) hwho (by omega)
    · exact hsk0
    · exact hsk1
    all_goals rfl
  have hst01 : Steps signImage s 24 24 u2 := Steps.of_eq (hst0.trans hst1) rfl rfl
  have hhash : SimRun signImage s (HashSpec.query (wireFtsPrf pos who (leaf / 2) skSeed)) 25
      (fun u3 p c => u3 = writeHash u2 p ∧
        c.steps ≤ 25 ∧ c.cycles ≤ 25 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1) :=
    (simRun_steps_then_cost hst01 (simRun_hash_one hf_ec hu2_5 hhv hq (wireFtsPrf_blocks pos who (leaf / 2) skSeed))).conseq
      (by decide) fun u3 p c ⟨hu, hst, hc, hb, hk⟩ _ => ⟨hu, by omega, by omega, hb, hk⟩
  have hsub2 : CodeAt signImage 0x1be4#64 tmBlkPrfPost := tm_code_sub (lo := 26) (len := 10) (by decide)
  have hfin := simRun_then_steps_cost hhash (k := 10) (cyc := 10)
    (f := fun u3 => tmSymPrfPost.res.st.toState u3 (tmSymPrfPost.res.pc.eval u3))
    fun u3 p hu3 => by
      subst hu3
      have hu3pc : (writeHash u2 p).pc = 0x1be4#64 := by change u2.pc + 4#64 = _; rw [hu2pc]; decide
      have hwh12 : (writeHash u2 p).getReg .x12 = ADDR_HOUT := hu2_12
      have hobl2 : tmSymPrfPost.res.obligs (writeHash u2 p) := by
        simp only [Result.obligs, tmSymPrfPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hwh12, ADDR_HOUT, accessValid, rangeValid, MEMORY_BYTES]
        decide
      exact Steps.of_eq (symRun_sound tmSymPrfPost hsub2 (writeHash u2 p) hu3pc hobl2) rfl rfl
  refine hfin.conseq (by decide) ?_
  rintro t p c ⟨u3, rfl, rfl, hst, hcyc, hblk, hcal⟩ _
  have hu3_12 : (writeHash u2 p).getReg .x12 = ADDR_HOUT := hu2_12
  have hwh := writeHash_getMem_eq u2 p
  have hwh' : (writeHash u2 p).getMem ADDR_HOUT = p.extractLsb' 0 64 ∧
      (writeHash u2 p).getMem (ADDR_HOUT + 8#64) = p.extractLsb' 64 64 ∧
      (writeHash u2 p).getMem (ADDR_HOUT + 16#64) = p.extractLsb' 128 64 ∧
      (writeHash u2 p).getMem (ADDR_HOUT + 24#64) = p.extractLsb' 192 64 := by
    simpa [hu2_12] using hwh
  have hsr := seedNode_parts (p.extractLsb' 0 128)
  have hex := extract256_lo_words p
  have hregs34 : RegsPreserved tmInnerClob (writeHash u2 p)
      (tmSymPrfPost.res.st.toState (writeHash u2 p) (tmSymPrfPost.res.pc.eval (writeHash u2 p))) :=
    SymState.regsPreserved tmPresPrfPost _ _
  have hmem34 : MemEqOutside [(0x1800, 0x1820)] (writeHash u2 p)
      (tmSymPrfPost.res.st.toState (writeHash u2 p) (tmSymPrfPost.res.pc.eval (writeHash u2 p))) :=
    SymState.memEqOutside _ _ (by
      intro kv hkv addr had
      have hdisj := had (0x1800, 0x1820) List.mem_cons_self
      simp only [tmSymPrfPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;>
        (simp only [Addr.eval]; intro heq; have h := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at h; omega))
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega, by omega, hblk, hcal⟩
  · simp only [SymState.toState_pc, tmSymPrfPost.res, E.eval]
  · simp only [SymState.toState_getReg, tmSymPrfPost.res, RegFile.get, E.eval, hu3_12, hwh'.1, hsr.1, hex.1]
  · simp only [SymState.toState_getReg, tmSymPrfPost.res, RegFile.get, E.eval, BinOp.eval, hu3_12, hwh'.2.1, hsr.2.1, hex.2.1]
  · simp only [SymState.toState_getReg, tmSymPrfPost.res, RegFile.get, E.eval, hsr.2.2]
  · simp only [SymState.toState_getMem, tmSymPrfPost.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_PRF_CACHE]
    repeat' first | rw [ite_true] | rw [if_pos (by decide)] | rw [if_neg (by decide)]
    rw [hu3_12, hwh'.2.2.1, hex.2.2.1]
  · simp only [SymState.toState_getMem, tmSymPrfPost.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_PRF_CACHE,
      show (6144#64 + 8#64 : Word) = 6152#64 from rfl]
    repeat' first | rw [ite_true] | rw [if_pos rfl] | rw [if_pos (by decide)] | rw [if_neg (by decide)]
    rw [hu3_12, hwh'.2.2.2, hex.2.2.2]
  · exact hregs02.trans ((writeHash_regsPreserved tmInnerClob u2 p).trans hregs34 (fun _ h => h) (fun _ h => h))
      (fun _ h => h) (fun _ h => h)
  · intro a ha
    have ha18 : ∀ r ∈ ([(0x1800, 0x1820)] : List (Nat × Nat)), a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
      intro r hr; simp at hr; subst hr; exact ha _ (by simp)
    have ha10 : ∀ r ∈ ([(0x1000, 0x1040)] : List (Nat × Nat)), a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
      intro r hr; simp at hr; subst hr; exact ha _ (by simp)
    have ha12 : ∀ off : Nat, off ≤ 24 → a ≠ ADDR_HOUT + BitVec.ofNat 64 off := fun off hoff heq => by
      have h := congrArg BitVec.toNat heq
      have hlt := ha (0x1200, 0x1220) (by simp)
      rw [BitVec.toNat_add] at h; simp [ADDR_HOUT] at h; rcases hlt with lt1 | ge2 <;> omega
    have hwh_ne := writeHash_getMem_ne u2 p a
      (by rw [hu2_12]; simpa [BitVec.add_zero] using ha12 0 (by decide))
      (by rw [hu2_12]; exact ha12 8 (by decide))
      (by rw [hu2_12]; exact ha12 16 (by decide))
      (by rw [hu2_12]; exact ha12 24 (by decide))
    rw [hmem34 a ha18, hwh_ne, hmem12 a ha10, hmem01 a]

def tmLeafPost (pos who15 x15 who leaf : Nat) (spT : Word) (s t : MachineState)
    (res : Node × Option Node) : Prop :=
  t.pc = (if leaf + 1 < 4 then 0x1b80#64 else 0x1cf0#64) ∧
  t.getReg .x2 = spT ∧
  t.getReg .x4 = BitVec.ofNat 64 pos ∧
  t.getReg .x8 = BitVec.ofNat 64 x15 ∧
  t.getReg .x9 = BitVec.ofNat 64 who15 ∧
  t.getReg .x18 = s.getReg .x18 ∧
  t.getReg .x19 = BitVec.ofNat 64 who ∧
  t.getReg .x20 = BitVec.ofNat 64 (leaf + 1) ∧
  RegsPreserved tmLeafClob s t ∧
  InChain res.1 ∧
  EbufSlotAt t leaf res.1 ∧
  (if who = who15 ∧ leaf = x15 then
     ∃ nL, res.2 = some nL ∧ InStep1 nL ∧ NarrSlotAt t 4 nL
   else
     res.2 = none) ∧
  MemEqOutside
    (if who = who15 ∧ leaf = x15 then
       [(0x1000, 0x1040), (0x1200, 0x1220),
        (0x1400 + 32 * leaf, 0x1400 + 32 * leaf + 32), (0x2080, 0x20A0),
        (spT.toNat - 48, spT.toNat)]
     else
       [(0x1000, 0x1040), (0x1200, 0x1220),
        (0x1400 + 32 * leaf, 0x1400 + 32 * leaf + 32)]) s t

private def tmLeafGuardPost (pos who15 x15 who leaf : Nat) (spT : Word) (s u3 : MachineState)
    (gr : Node × Option Node) : Prop :=
  u3.pc = 0x1c64#64 ∧
  u3.getReg .x2 = spT ∧
  u3.getReg .x4 = BitVec.ofNat 64 pos ∧
  u3.getReg .x8 = BitVec.ofNat 64 x15 ∧
  u3.getReg .x9 = BitVec.ofNat 64 who15 ∧
  u3.getReg .x18 = s.getReg .x18 ∧
  u3.getReg .x19 = BitVec.ofNat 64 who ∧
  u3.getReg .x20 = BitVec.ofNat 64 leaf ∧
  u3.getReg .x14 = nodeLo0 gr.1 ∧
  u3.getReg .x15 = nodeLo1 gr.1 ∧
  u3.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gr.1) ∧
  (∀ m, gr.2 = some m → InStep1 m) ∧
  RegsPreserved tmInnerClob s u3 ∧
  (if who = who15 ∧ leaf = x15 then ∃ mid, gr.2 = some mid ∧ NarrSlotAt u3 4 mid else gr.2 = none) ∧
  MemEqOutside
    (if who = who15 ∧ leaf = x15 then
       [(0x1000, 0x1040), (0x1200, 0x1220), (0x2080, 0x20A0), (spT.toNat - 48, spT.toNat)]
     else
       [(0x1000, 0x1040), (0x1200, 0x1220)]) s u3

private theorem tmLeafGuard_spec
    (pos who15 x15 who leaf : Nat) (cw : Cw3)
    (hpos : pos < 2 ^ 37) (hx : x15 < 4) (hwho15 : who15 < 512) (hwho : who < 512) (hlf : leaf < 4)
    (hcw0 : cw 0 ≤ 12) (hcw1 : cw 1 ≤ 12) (hcw2 : cw 2 ≤ 11)
    (sd : Node) (hsd : InStep1 sd)
    (spT : Word) (hspLo : 0x10000 + 48 ≤ spT.toNat) (hspHi : spT.toNat ≤ RODATA_LO) (hspAl : spT.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = 0x1c20#64) (hsp : s.getReg .x2 = spT)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 pos)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 x15)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 who15)
    (hx18 : s.getReg .x18 = (packCw3 cw).zeroExtend 64)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 who)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 leaf)
    (ha4 : s.getReg .x14 = nodeLo0 sd)
    (ha5 : s.getReg .x15 = nodeLo1 sd)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sd)) :
    SimRun signImage s
      (ftsGuardWithSave pos S_TERM 2 who leaf CAPS_TERM_2 true
        (if who = who15 ∧ leaf = x15 then some (cw 2) else none) sd) 385
      (fun u3 gr c =>
        tmLeafGuardPost pos who15 x15 who leaf spT s u3 gr ∧
        c.steps ≤ 385 ∧ c.cycles ≤ 17 + (60 + (30 + ORACLE_QUERY_RISCV_CYCLES) * 11) ∧
        c.blocks = 11 ∧ c.calls = 11) := by
  have hcw2' : cw 2 ≤ 12 := by omega
  have hpk := packCw3_zeroExtend cw hcw0 hcw1 hcw2'
  have hcw2ext := cw3_byte_extract cw hcw0 hcw1 hcw2' 2 (by decide)
  have hsubG : CodeAt signImage 0x1c20#64 tmBlkLeafGuardPre := tm_code_sub (lo := 41) (len := 16) (by decide)
  have hstG := Steps.of_eq (symRun_sound tmSymLeafGuardPre hsubG s hpc trivial) rfl rfl
  set u1 := tmSymLeafGuardPre.res.st.toState s (tmSymLeafGuardPre.res.pc.eval s) with hu1
  have hu1pc : u1.pc = 0x1c60#64 := by simp only [hu1, SymState.toState_pc, tmSymLeafGuardPre.res, E.eval]
  have hregs01 : RegsPreserved tmInnerClob s u1 := SymState.regsPreserved tmPresLeafGuardPre s _
  have hmem01 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil tmNilLeafGuardPre s _
  have hu1sp : u1.getReg .x2 = spT := (hregs01 .x2 (by unfold tmInnerClob; decide)).trans hsp
  have hu1_13 : u1.getReg .x13 = BitVec.ofNat 64 (if decide (who = who15 ∧ leaf = x15) then 1 else 0) := by
    simp only [hu1, SymState.toState_getReg, tmSymLeafGuardPre.res, RegFile.get, E.eval, BinOp.eval, hx19, hx9, hx20, hx8]
    exact bv_ult_or_one_eq (by omega) (by omega) (by omega) (by omega)
  have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 (cw 2) := by
    simp only [hu1, SymState.toState_getReg, tmSymLeafGuardPre.res, RegFile.get, E.eval, BinOp.eval, hx18, hpk]
    simpa [show (⟨2, (by decide : 2 < 3)⟩ : Fin 3) = 2 from rfl] using hcw2ext
  have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (w0FtsGuard S_TERM 2 who leaf) := by
    simp only [hu1, SymState.toState_getReg, tmSymLeafGuardPre.res, RegFile.get, E.eval, BinOp.eval, hx19, hx20]
    have hpre : (0x5003#64 : Word) =
        ((BitVec.ofNat 64 TAG_FTS_GUARD) ||| (BitVec.ofNat 64 S_TERM <<< 8)) ||| (BitVec.ofNat 64 2 <<< 13) := rfl
    rw [hpre]
    exact w0FtsGuard_bv S_TERM 2 who leaf (by unfold S_TERM; decide) (by decide) hwho (by omega)
  have hjal1 := tm_jal_ra_at (lo := 57) (w := 0xe39ff0ef#32) (off := 0x1ffe38#21) (by decide)
    (by decide) rfl u1 hu1pc
  set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1ffe38#21) with hu2
  have hu2pc : u2.pc = SG_PC_fts_guard_opt := by
    change u1.pc + signExtend21 0x1ffe38#21 = SG_PC_fts_guard_opt; rw [hu1pc, SG_PC_fts_guard_opt]; decide
  have hu2_reg : ∀ r, r ≠ .x1 → u2.getReg r = u1.getReg r := fun r hr => by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hmem02 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem01]
  have hfgo := ftsGuardOpt_wire_spec S_TERM 2 who leaf pos CAPS_TERM_2 (cw 2) 4 true
    (decide (who = who15 ∧ leaf = x15)) sd (by unfold S_TERM; decide) (by decide) hwho (by omega)
    (by unfold CAPS_TERM_2; decide) hcw2 (by decide) spT (by omega) hspHi hspAl u2 hu2pc
    (by rw [hu2_reg .x2 (by decide), hu1sp]) (by rw [hu2_reg .x10 (by decide), hu1_10])
    (by rw [hu2_reg .x11 (by decide)]; simp only [hu1, SymState.toState_getReg, tmSymLeafGuardPre.res, RegFile.get, E.eval, hx4])
    (by rw [hu2_reg .x12 (by decide)]; simp only [hu1, SymState.toState_getReg, tmSymLeafGuardPre.res, RegFile.get, E.eval]; unfold CAPS_TERM_2; rfl)
    (by rw [hu2_reg .x13 (by decide), hu1_13])
    (by rw [hu2_reg .x14 (by decide)]; simp only [hu1, SymState.toState_getReg, tmSymLeafGuardPre.res, RegFile.get, E.eval, ha4])
    (by rw [hu2_reg .x15 (by decide)]; simp only [hu1, SymState.toState_getReg, tmSymLeafGuardPre.res, RegFile.get, E.eval, ha5])
    (by rw [hu2_reg .x16 (by decide)]; simp only [hu1, SymState.toState_getReg, tmSymLeafGuardPre.res, RegFile.get, E.eval, ha6])
    (by rw [hu2_reg .x17 (by decide)]; simp only [hu1, SymState.toState_getReg, tmSymLeafGuardPre.res, RegFile.get, E.eval]; rfl)
    (by rw [hu2_reg .x5 (by decide), hu1_5])
    (by rw [hu2_reg .x6 (by decide)]; simp only [hu1, SymState.toState_getReg, tmSymLeafGuardPre.res, RegFile.get, E.eval])
  have heqS : (if (decide (who = who15 ∧ leaf = x15)) = true then some (cw 2) else none) =
      (if who = who15 ∧ leaf = x15 then some (cw 2) else none) := by
    by_cases h : who = who15 ∧ leaf = x15 <;> simp [h]
  rw [← heqS]
  refine (SimRun.steps_then (hstG.trans hjal1) hfgo).conseq (by unfold CAPS_TERM_2; decide) ?_
  rintro u3 gr c ⟨c', ⟨hu3pc, hu3_14, hu3_15, hu3_16, hS1, _, hregsF, hmemF, hst', hcyc', hblk', hcal'⟩, _, rfl⟩ _
  have hfgoSub : ∀ r, r ∈ ftsGuardOptClob → r ∈ tmInnerClob := by unfold ftsGuardOptClob tmInnerClob; decide
  have hu2p : RegsPreserved [.x1] u1 u2 := fun r hr => hu2_reg r (by intro h; subst h; simp at hr)
  have hregs03 : RegsPreserved tmInnerClob s u3 :=
    hregs01.trans (hu2p.trans hregsF (by unfold tmInnerClob; decide) hfgoSub) (fun _ h => h) (fun _ h => h)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hu3_14, hu3_15, hu3_16, (hS1 hsd).2, hregs03, ?_, ?_⟩,
    by change 16 + 1 + c'.steps ≤ _; unfold CAPS_TERM_2 at hst'; omega,
    by change 16 + 1 + c'.cycles ≤ _; unfold CAPS_TERM_2 at hcyc'; omega,
    by simp [ExecCost.add, hblk', CAPS_TERM_2],
    by simp [ExecCost.add, hcal', CAPS_TERM_2]⟩
  · rw [hu3pc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc]; decide
  · exact (hregs03 .x2 (by unfold tmInnerClob; decide)).trans hsp
  · exact (hregs03 .x4 (by unfold tmInnerClob; decide)).trans hx4
  · exact (hregs03 .x8 (by unfold tmInnerClob; decide)).trans hx8
  · exact (hregs03 .x9 (by unfold tmInnerClob; decide)).trans hx9
  · exact hregs03 .x18 (by unfold tmInnerClob; decide)
  · exact (hregs03 .x19 (by unfold tmInnerClob; decide)).trans hx19
  · exact (hregs03 .x20 (by unfold tmInnerClob; decide)).trans hx20
  · by_cases h : who = who15 ∧ leaf = x15 <;> simp [h] at hmemF ⊢; exact hmemF.1; exact hmemF.1
  · by_cases h : who = who15 ∧ leaf = x15 <;> simp [h] at hmemF ⊢
    · exact fun a ha => (hmemF.2 a ha).trans (hmem02 a)
    · exact fun a ha => (hmemF.2 a ha).trans (hmem02 a)

private theorem tmLeafTail_spec
    (pos who15 x15 who leaf : Nat)
    (hwho : who < 512) (hlf : leaf < 4)
    (spT : Word) (s u3 : MachineState) (gr : Node × Option Node)
    (hg : tmLeafGuardPost pos who15 x15 who leaf spT s u3 gr) :
    SimRun signImage u3
      (do let ans ← HashSpec.query (wireFtsLeaf pos who leaf gr.1); pure (chainNodeOf ans, gr.2)) 50
      (fun t res c =>
        tmLeafPost pos who15 x15 who leaf spT s t res ∧
        c.steps ≤ 50 ∧ c.cycles ≤ 53 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1) := by
  obtain ⟨hu3pc, hu3sp, hu3_4, hu3_8, hu3_9, hu3_18, hu3_19, hu3_20, hu3_14, hu3_15, hu3_16,
    hgrS1, hregs03, hgrN, hmem03⟩ := hg
  have hsubLH : CodeAt signImage 0x1c64#64 tmBlkLeafHashPre := tm_code_sub (lo := 58) (len := 21) (by decide)
  have hoblLH : tmSymLeafHashPre.res.obligs u3 := by
    simp only [Result.obligs, tmSymLeafHashPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      accessValid, rangeValid, MEMORY_BYTES] <;> decide
  have hstLH : Steps signImage u3 21 21 (tmSymLeafHashPre.res.st.toState u3 (tmSymLeafHashPre.res.pc.eval u3)) :=
    Steps.of_eq (symRun_sound tmSymLeafHashPre hsubLH u3 hu3pc hoblLH) rfl rfl
  set u4 := tmSymLeafHashPre.res.st.toState u3 (tmSymLeafHashPre.res.pc.eval u3) with hu4
  have hu4pc : u4.pc = 0x1cb8#64 := by simp only [hu4, SymState.toState_pc, tmSymLeafHashPre.res, E.eval]
  have hregs34 : RegsPreserved tmInnerClob u3 u4 := SymState.regsPreserved tmPresLeafHashPre u3 _
  have hmem34 : MemEqOutside [(0x1000, 0x1040)] u3 u4 := SymState.memEqOutside u3 _ (by
    intro kv hkv addr had
    have hdisj := had (0x1000, 0x1040) List.mem_cons_self
    simp only [tmSymLeafHashPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval]; intro heq; have h := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at h; omega))
  have hf_ec := tm_ecall_at (lo := 79) (by decide) (by decide) u4 hu4pc
  have hu4_5 : u4.getReg .x5 = 0#64 := by simp only [hu4, SymState.toState_getReg, tmSymLeafHashPre.res, RegFile.get, E.eval]
  have hu4_10 : u4.getReg .x10 = ADDR_HBUF := by
    simp only [hu4, SymState.toState_getReg, tmSymLeafHashPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hu4_11 : u4.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by
    simp only [hu4, SymState.toState_getReg, tmSymLeafHashPre.res, RegFile.get, E.eval]
  have hu4_12 : u4.getReg .x12 = ADDR_HOUT := by
    simp only [hu4, SymState.toState_getReg, tmSymLeafHashPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hhv : hashArgumentsValid u4 = true :=
    hashArgumentsValid_of u4 ADDR_HBUF ADDR_HOUT 1 hu4_10 hu4_11 hu4_12 (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u4 = wireFtsLeaf pos who leaf gr.1 := by
    rw [hashInput_eq_mkQuery u4 ADDR_HBUF 1 (by decide) hu4_10 hu4_11 (by decide) (by decide)]
    apply mkQuery_congr; intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [hu4, tmSymLeafHashPre.res, SymState.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
          ADDR_HBUF, hu3_4, hu3_14, hu3_15, hu3_16, hu3_19, hu3_20,
          show (0x1000#64 + BitVec.ofNat 64 (8 * 0) : Word) = 4096#64 from rfl,
          show (0x1000#64 + BitVec.ofNat 64 (8 * 1) : Word) = 4104#64 from rfl,
          show (0x1000#64 + BitVec.ofNat 64 (8 * 2) : Word) = 4112#64 from rfl,
          show (0x1000#64 + BitVec.ofNat 64 (8 * 3) : Word) = 4120#64 from rfl,
          show (0x1000#64 + BitVec.ofNat 64 (8 * 4) : Word) = 4128#64 from rfl,
          show (0x1000#64 + BitVec.ofNat 64 (8 * 5) : Word) = 4136#64 from rfl,
          show (0x1000#64 + BitVec.ofNat 64 (8 * 6) : Word) = 4144#64 from rfl,
          show (0x1000#64 + BitVec.ofNat 64 (8 * 7) : Word) = 4152#64 from rfl]
       repeat' first | rw [ite_true] | rw [if_pos rfl] | rw [if_neg (by decide)])
    · simp only [show (8#64 : Word).toNat % 64 = 8 from rfl,
        show (20#64 : Word).toNat % 64 = 20 from rfl,
        show (40#64 : Word).toNat % 64 = 40 from rfl,
        show (5#64 : Word) = BitVec.ofNat 64 TAG_FTS_LEAF from rfl]
      exact w0FtsLeaf_bv who leaf gr.1 hwho hlf
    all_goals rfl
  have hhash : SimRun signImage u3 (HashSpec.query (wireFtsLeaf pos who leaf gr.1)) 22
      (fun u5 ans c => u5 = writeHash u4 ans ∧
        c.steps ≤ 22 ∧ c.cycles ≤ 22 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1) :=
    (simRun_steps_then_cost hstLH (simRun_hash_one hf_ec hu4_5 hhv hq (wireFtsLeaf_blocks pos who leaf gr.1))).conseq
      (by decide) fun u5 ans c ⟨hu, hst, hc, hb, hk⟩ _ => ⟨hu, by omega, by omega, hb, hk⟩
  refine (simRun_bind_cost hhash (m₂ := 28) (y₂ := 31) (b₂ := 0) (k₂ := 0)
    (Q := tmLeafPost pos who15 x15 who leaf spT s)
    fun u5 ans hu5 => by
    subst hu5
    have hu5pc : (writeHash u4 ans).pc = 0x1cbc#64 := by change u4.pc + 4#64 = _; rw [hu4pc]; decide
    have hwh := writeHash_getMem_eq u4 ans
    have hwh' : (writeHash u4 ans).getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        (writeHash u4 ans).getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        (writeHash u4 ans).getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        (writeHash u4 ans).getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 := by
      simpa [hu4_12] using hwh
    have hsubA : CodeAt signImage 0x1cbc#64 tmBlkLeafHoutArgs := tm_code_sub (lo := 80) (len := 2) (by decide)
    have hstA : Steps signImage (writeHash u4 ans) 2 2
        (tmSymLeafHoutArgs.res.st.toState (writeHash u4 ans) (tmSymLeafHoutArgs.res.pc.eval (writeHash u4 ans))) :=
      Steps.of_eq (symRun_sound tmSymLeafHoutArgs hsubA (writeHash u4 ans) hu5pc trivial) rfl rfl
    set u6 := tmSymLeafHoutArgs.res.st.toState (writeHash u4 ans) (tmSymLeafHoutArgs.res.pc.eval (writeHash u4 ans)) with hu6
    have hu6pc : u6.pc = 0x1cc4#64 := by simp only [hu6, SymState.toState_pc, tmSymLeafHoutArgs.res, E.eval]
    have hjal2 := tm_jal_ra_at (lo := 82) (w := 0xebcff0ef#32) (off := 0x1ff6bc#21) (by decide)
      (by decide) rfl u6 hu6pc
    set u7 := (u6.setReg .x1 (u6.pc + 4#64)).setPC (u6.pc + signExtend21 0x1ff6bc#21) with hu7
    have hu7pc : u7.pc = SG_PC_hout_red := by
      change u6.pc + signExtend21 0x1ff6bc#21 = SG_PC_hout_red; rw [hu6pc, SG_PC_hout_red]; decide
    have hu7_reg : ∀ r, r ≠ .x1 → u7.getReg r = u6.getReg r := fun r hr => by
      rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
    have hu6_mem : ∀ a, u6.getMem a = (writeHash u4 ans).getMem a := SymState.memEq_of_nil tmNilLeafHoutArgs _ _
    obtain ⟨u8, hstHR, hu8pc, hu8_14, hu8_15, hu8_16, hregsHR, hmemHR⟩ :=
      houtRed_chain_spec Base.codeAt_houtRed_sign u7 hu7pc ans
        (by rw [hu7, MachineState.getMem_setPC, MachineState.getMem_setReg, hu6_mem, hwh'.1])
        (by rw [hu7, MachineState.getMem_setPC, MachineState.getMem_setReg, hu6_mem, hwh'.2.1])
        (by rw [hu7, MachineState.getMem_setPC, MachineState.getMem_setReg, hu6_mem, hwh'.2.2.1])
        (by rw [hu7_reg .x10 (by decide)]; simp only [hu6, SymState.toState_getReg, tmSymLeafHoutArgs.res, RegFile.get, E.eval])
        (by rw [hu7_reg .x11 (by decide)]; simp only [hu6, SymState.toState_getReg, tmSymLeafHoutArgs.res, RegFile.get, E.eval])
    have hu8pc' : u8.pc = 0x1cc8#64 := by
      rw [hu8pc, hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu6pc]; decide
    have hregs38 : RegsPreserved tmInnerClob u3 u8 := by
      have hregsA : RegsPreserved tmInnerClob (writeHash u4 ans) u6 := SymState.regsPreserved tmPresLeafHoutArgs _ _
      have hu7p : RegsPreserved [.x1] u6 u7 := fun r hr => hu7_reg r (by intro h; subst h; simp at hr)
      have hhrSub : ∀ r, r ∈ houtRedClob → r ∈ tmInnerClob := by unfold houtRedClob tmInnerClob; decide
      exact hregs34.trans ((writeHash_regsPreserved tmInnerClob u4 ans).trans
        (hregsA.trans (hu7p.trans hregsHR (by unfold tmInnerClob; decide) hhrSub) (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
    have hregs08 : RegsPreserved tmInnerClob s u8 := hregs03.trans hregs38 (fun _ h => h) (fun _ h => h)
    have hu8_20 : u8.getReg .x20 = BitVec.ofNat 64 leaf := (hregs38 .x20 (by unfold tmInnerClob; decide)).trans hu3_20
    have hsubSL : CodeAt signImage 0x1cc8#64 tmBlkLeafStoreLoop := tm_code_sub (lo := 83) (len := 10) (by decide)
    have hvalEbuf : ∀ off, off ≤ 16 → off % 8 = 0 →
        accessValid (ebufAddr leaf + BitVec.ofNat 64 off) 8 = true := by
      intro off hoff hal; refine accessValid_of_nat _ 8 ?_ ?_
      · rw [ebufAddr_add_toNat leaf off (by omega) (by omega)]; unfold MEMORY_BYTES; omega
      · rw [ebufAddr_add_toNat leaf off (by omega) (by omega)]; omega
    have hoblSL : tmSymLeafStoreLoop.res.obligs u8 := by
      have hv0 : accessValid (ebufAddr leaf + BitVec.ofNat 64 0) 8 = true := hvalEbuf 0 (by decide) (by decide)
      have hv8 : accessValid (ebufAddr leaf + BitVec.ofNat 64 8) 8 = true := hvalEbuf 8 (by decide) (by decide)
      have hv16 : accessValid (ebufAddr leaf + BitVec.ofNat 64 16) 8 = true := hvalEbuf 16 (by decide) (by decide)
      simp only [Result.obligs, tmSymLeafStoreLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu8_20, show (5#64 : Word).toNat % 64 = 5 from rfl,
        bv_ebuf_off_eq leaf 0 (by omega) (by decide),
        bv_ebuf_off_eq leaf 8 (by omega) (by decide),
        bv_ebuf_off_eq leaf 16 (by omega) (by decide)]
      simp only [hv0, hv8, hv16, true_and, and_true]
    have hstSL : Steps signImage u8 10 10
        (tmSymLeafStoreLoop.res.st.toState u8 (tmSymLeafStoreLoop.res.pc.eval u8)) :=
      Steps.of_eq (symRun_sound tmSymLeafStoreLoop hsubSL u8 hu8pc' hoblSL) rfl rfl
    have hstAll : Steps signImage (writeHash u4 ans) 28 31
        (tmSymLeafStoreLoop.res.st.toState u8 (tmSymLeafStoreLoop.res.pc.eval u8)) :=
      Steps.of_eq (((hstA.trans hjal2).trans hstHR).trans hstSL) rfl rfl
    refine (SimRun.of_steps_val (chainNodeOf ans, gr.2) hstAll).conseq (le_refl _) ?_
    rintro t _ c' ⟨rfl, rfl, rfl⟩ _
    have hregsSL : RegsPreserved tmLeafClob u8 (tmSymLeafStoreLoop.res.st.toState u8 (tmSymLeafStoreLoop.res.pc.eval u8)) :=
      SymState.regsPreserved tmPresLeafStoreLoop u8 _
    have hregs3SL : RegsPreserved tmLeafClob u3 (tmSymLeafStoreLoop.res.st.toState u8 (tmSymLeafStoreLoop.res.pc.eval u8)) :=
      hregs38.trans hregsSL (fun r hr => by unfold tmLeafClob; exact List.mem_cons_of_mem _ hr) (fun _ h => h)
    have hregsAll : RegsPreserved tmLeafClob s (tmSymLeafStoreLoop.res.st.toState u8 (tmSymLeafStoreLoop.res.pc.eval u8)) :=
      hregs08.trans hregsSL (fun r hr => by unfold tmLeafClob; exact List.mem_cons_of_mem _ hr) (fun _ h => h)
    have hinc : BitVec.ofNat 64 leaf + 1#64 = BitVec.ofNat 64 (leaf + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    have hne_ebuf : ∀ a b : Nat, a ≤ 16 → b ≤ 16 → a ≠ b →
        ebufAddr leaf + BitVec.ofNat 64 a ≠ ebufAddr leaf + BitVec.ofNat 64 b := fun a b ha hb hab heq => by
      have h := congrArg BitVec.toNat heq
      rw [ebufAddr_add_toNat leaf a (by omega) (by omega), ebufAddr_add_toNat leaf b (by omega) (by omega)] at h; omega
    have hmemSL : MemEqOutside [(0x1400 + 32 * leaf, 0x1400 + 32 * leaf + 32)] u8
        (tmSymLeafStoreLoop.res.st.toState u8 (tmSymLeafStoreLoop.res.pc.eval u8)) :=
      SymState.memEqOutside u8 _ (by
        intro kv hkv addr had
        have hdisj : addr.toNat < 5120 + 32 * leaf ∨ 5120 + 32 * leaf + 32 ≤ addr.toNat :=
          had (0x1400 + 32 * leaf, 0x1400 + 32 * leaf + 32) List.mem_cons_self
        simp only [tmSymLeafStoreLoop.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl <;>
          (simp only [Addr.eval, E.eval, BinOp.eval, hu8_20, show (5#64 : Word).toNat % 64 = 5 from rfl,
            bv_ebuf_off_eq leaf 0 (by omega) (by decide),
            bv_ebuf_off_eq leaf 8 (by omega) (by decide),
            bv_ebuf_off_eq leaf 16 (by omega) (by decide)];
           intro heq; have h := congrArg BitVec.toNat heq
           (first
           | rw [ebufAddr_add_toNat leaf 0 (by omega) (by decide)] at h
           | rw [ebufAddr_add_toNat leaf 8 (by omega) (by decide)] at h
           | rw [ebufAddr_add_toNat leaf 16 (by omega) (by decide)] at h)
           omega))
    have hmem38 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] u3 u8 := by
      intro a ha
      have h10 : ∀ r ∈ ([(0x1000, 0x1040)] : List (Nat × Nat)), a.toNat < r.1 ∨ r.2 ≤ a.toNat :=
        fun r hr => ha r (by simp at hr; subst hr; simp)
      have h12 : ∀ off : Nat, off ≤ 24 → a ≠ ADDR_HOUT + BitVec.ofNat 64 off := fun off hoff heq => by
        have h := congrArg BitVec.toNat heq
        have hlt := ha (0x1200, 0x1220) (by simp)
        rw [BitVec.toNat_add] at h; simp [ADDR_HOUT] at h; rcases hlt with lt1 | ge2 <;> omega
      have hwh_ne := writeHash_getMem_ne u4 ans a
        (by rw [hu4_12]; simpa [BitVec.add_zero] using h12 0 (by decide))
        (by rw [hu4_12]; exact h12 8 (by decide))
        (by rw [hu4_12]; exact h12 16 (by decide))
        (by rw [hu4_12]; exact h12 24 (by decide))
      rw [hmemHR a, hu7, MachineState.getMem_setPC, MachineState.getMem_setReg, hu6_mem, hwh_ne, hmem34 a h10]
    refine ⟨⟨?_, (hregs3SL .x2 (by unfold tmLeafClob tmInnerClob; decide)).trans hu3sp,
      (hregs3SL .x4 (by unfold tmLeafClob tmInnerClob; decide)).trans hu3_4,
      (hregs3SL .x8 (by unfold tmLeafClob tmInnerClob; decide)).trans hu3_8,
      (hregs3SL .x9 (by unfold tmLeafClob tmInnerClob; decide)).trans hu3_9,
      (hregs3SL .x18 (by unfold tmLeafClob tmInnerClob; decide)).trans hu3_18,
      (hregs3SL .x19 (by unfold tmLeafClob tmInnerClob; decide)).trans hu3_19,
      ?_, hregsAll, inChain_chainNodeOf ans, ⟨?_, ?_, ?_⟩, ?_, ?_⟩,
      by decide, by decide, rfl, rfl⟩
    · simp only [SymState.toState_pc, tmSymLeafStoreLoop.res, E.eval, CmpOp.eval, BinOp.eval, hu8_20, hinc,
        bv_ult_nat_iff (by omega : leaf + 1 < 2 ^ 64) (by decide : 4 < 2 ^ 64)]
      by_cases hlt : leaf + 1 < 4 <;> simp [hlt]
    · simp only [SymState.toState_getReg, tmSymLeafStoreLoop.res, RegFile.get, E.eval, BinOp.eval, hu8_20, hinc]
    · rw [← BitVec.add_zero (ebufAddr leaf)]
      simp only [SymState.toState_getMem, tmSymLeafStoreLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hu8_20, show (5#64 : Word).toNat % 64 = 5 from rfl,
        bv_ebuf_off_eq leaf 0 (by omega) (by decide),
        bv_ebuf_off_eq leaf 8 (by omega) (by decide),
        bv_ebuf_off_eq leaf 16 (by omega) (by decide), hu8_14]
      repeat' first | rw [ite_true] | rw [if_neg (hne_ebuf _ _ (by decide) (by decide) (by decide))]
      try rfl
    · simp only [SymState.toState_getMem, tmSymLeafStoreLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hu8_20, show (5#64 : Word).toNat % 64 = 5 from rfl,
        bv_ebuf_off_eq leaf 0 (by omega) (by decide),
        bv_ebuf_off_eq leaf 8 (by omega) (by decide),
        bv_ebuf_off_eq leaf 16 (by omega) (by decide), hu8_15]
      repeat' first | rw [ite_true] | rw [if_neg (hne_ebuf _ _ (by decide) (by decide) (by decide))]
      try rfl
    · simp only [SymState.toState_getMem, tmSymLeafStoreLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hu8_20, show (5#64 : Word).toNat % 64 = 5 from rfl,
        bv_ebuf_off_eq leaf 0 (by omega) (by decide),
        bv_ebuf_off_eq leaf 8 (by omega) (by decide),
        bv_ebuf_off_eq leaf 16 (by omega) (by decide), hu8_16]
      repeat' first | rw [ite_true] | rw [if_neg (hne_ebuf _ _ (by decide) (by decide) (by decide))]
      try rfl
    · by_cases h : who = who15 ∧ leaf = x15 <;> simp only [h, ↓reduceIte] at hgrN hgrS1 ⊢
      · obtain ⟨mid, hgr2, hns⟩ := hgrN
        refine ⟨mid, hgr2, hgrS1 mid hgr2, ?_⟩
        exact narrSlotAt_of_frame (narrSlotAt_of_frame hns hmem38
          (fun rng hr => by
            rcases List.mem_cons.mp hr with rfl | h1
            · right; decide
            · simp at h1; subst h1; right; decide) (by decide))
          hmemSL (fun rng hr => by simp at hr; subst hr; right; omega) (by decide)
      · exact hgrN
    · by_cases h : who = who15 ∧ leaf = x15
      · simp only [eq_true h, ↓reduceIte] at hmem03 ⊢
        intro a ha
        rw [hmemSL a (fun r hr => by rcases List.mem_singleton.mp hr with rfl; exact ha _ (by simp)),
            hmem38 a (fun r hr => by rcases List.mem_cons.mp hr with rfl | h1; exact ha _ (by simp); rcases List.mem_singleton.mp h1 with rfl; exact ha _ (by simp)),
            hmem03 a (fun r hr => by
              rcases List.mem_cons.mp hr with rfl | h1; exact ha _ (by simp)
              rcases List.mem_cons.mp h1 with rfl | h2; exact ha _ (by simp)
              rcases List.mem_cons.mp h2 with rfl | h3; exact ha _ (by simp)
              rcases List.mem_singleton.mp h3 with rfl; exact ha _ (by simp))]
      · simp only [eq_false h, ↓reduceIte] at hmem03 ⊢
        intro a ha
        rw [hmemSL a (fun r hr => by rcases List.mem_singleton.mp hr with rfl; exact ha _ (by simp)),
            hmem38 a (fun r hr => by rcases List.mem_cons.mp hr with rfl | h1; exact ha _ (by simp); rcases List.mem_singleton.mp h1 with rfl; exact ha _ (by simp)),
            hmem03 a (fun r hr => by rcases List.mem_cons.mp hr with rfl | h1; exact ha _ (by simp); rcases List.mem_singleton.mp h1 with rfl; exact ha _ (by simp))]
    ).conseq (by decide) ?_
  rintro t res c ⟨hp, hst, hcyc, hblk, hcal⟩ _
  exact ⟨hp, by omega, by omega, hblk, hcal⟩

private theorem tmLeafBody_spec
    (pos who15 x15 who leaf : Nat) (cw : Cw3)
    (hpos : pos < 2 ^ 37) (hx : x15 < 4) (hwho15 : who15 < 512) (hwho : who < 512) (hlf : leaf < 4)
    (hcw0 : cw 0 ≤ 12) (hcw1 : cw 1 ≤ 12) (hcw2 : cw 2 ≤ 11)
    (sd : Node) (hsd : InStep1 sd)
    (spT : Word) (hspLo : 0x10000 + 48 ≤ spT.toNat) (hspHi : spT.toNat ≤ RODATA_LO) (hspAl : spT.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = 0x1c20#64) (hsp : s.getReg .x2 = spT)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 pos)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 x15)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 who15)
    (hx18 : s.getReg .x18 = (packCw3 cw).zeroExtend 64)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 who)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 leaf)
    (ha4 : s.getReg .x14 = nodeLo0 sd)
    (ha5 : s.getReg .x15 = nodeLo1 sd)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sd)) :
    SimRun signImage s
      (tmLeafM pos who leaf (if who = who15 ∧ leaf = x15 then some (cw 2) else none) sd) 435
      (fun t res c =>
        tmLeafPost pos who15 x15 who leaf spT s t res ∧
        c.steps ≤ 435 ∧ c.cycles ≤ 468 + 12 * ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 12 ∧ c.calls = 12) := by
  have h1 := tmLeafGuard_spec pos who15 x15 who leaf cw hpos hx hwho15 hwho hlf hcw0 hcw1 hcw2 sd hsd
    spT hspLo hspHi hspAl s hpc hsp hx4 hx8 hx9 hx18 hx19 hx20 ha4 ha5 ha6
  have h2 := simRun_bind_cost h1 (m₂ := 50) (y₂ := 53 + ORACLE_QUERY_RISCV_CYCLES) (b₂ := 1) (k₂ := 1)
    (Q := tmLeafPost pos who15 x15 who leaf spT s)
    (fun u3 gr hg => tmLeafTail_spec pos who15 x15 who leaf hwho hlf spT s u3 gr hg)
  exact h2.conseq (by decide) fun t res c ⟨hp, hst, hcyc, hblk, hcal⟩ _ =>
    ⟨hp, by omega, by omega, by omega, by omega⟩

private theorem save_pair_eq (who who15 sib d x : Nat) :
    (match (if who = who15 then some (sib, d) else none) with
     | some p => if x = p.1 then some p.2 else none
     | none => none) =
    (if decide (who = who15 ∧ sib = x) = true then some d else none) := by
  by_cases hw : who = who15 <;> by_cases hx : sib = x <;> simp [hw, hx, eq_comm]

private theorem xor1_twice_eq1 {n : Nat} (hn : n < 2) : ((n ^^^ 1) ^^^ 1 = 0) ↔ (n ^^^ 1 = 1) := by
  have : n = 0 ∨ n = 1 := by omega
  rcases this with rfl | rfl <;> decide

private theorem xor1_lt2 {n : Nat} (hn : n < 2) : n ^^^ 1 < 2 := by
  have : n = 0 ∨ n = 1 := by omega
  rcases this with rfl | rfl <;> decide

private theorem bv_and_not1_even {n : Nat} (heven : n % 2 = 0) :
    BitVec.ofNat 64 n &&& ~~~1#64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat]
  cases i with
  | zero =>
    have h0 : n.testBit 0 = false := by simp [Nat.testBit_zero, heven]
    simp [h0]
  | succ k =>
    have h1 : (1 : Nat).testBit (k + 1) = false := by simp [Nat.testBit_succ]
    simp [h1, hi]

private theorem bv_or_right_comm (a b c : Word) : (a ||| b) ||| c = (a ||| c) ||| b := by
  rw [BitVec.or_assoc, BitVec.or_comm b c, ← BitVec.or_assoc]

private theorem tmMergeTail_spec
    (loHP : Nat) (hle : loHP + 4 ≤ 245)
    (wHP : BitVec 32) (offHP : BitVec 21) (hwHP : (ftsSignTermWords.drop loHP).take 1 = [wHP])
    (hdHP : decodeInstruction wHP = some (.base (.JAL .x1 offHP)))
    (hpcHP : BitVec.ofNat 64 (0x1b7c + 4 * loHP) + signExtend21 offHP = SG_PC_hash_pair)
    (wHR : BitVec 32) (offHR : BitVec 21) (hwHR : (ftsSignTermWords.drop (loHP + 3)).take 1 = [wHR])
    (hdHR : decodeInstruction wHR = some (.base (.JAL .x1 offHR)))
    (hpcHR : BitVec.ofNat 64 (0x1b7c + 4 * (loHP + 3)) + signExtend21 offHR = SG_PC_hout_red)
    (hHA : ∀ u2 : MachineState, u2.pc = BitVec.ofNat 64 (0x1b7c + 4 * (loHP + 1)) →
      ∃ u3 : MachineState, Steps signImage u2 2 2 u3 ∧
        u3.pc = BitVec.ofNat 64 (0x1b7c + 4 * (loHP + 3)) ∧
        u3.getReg .x10 = 121#64 ∧ u3.getReg .x11 = 134#64 ∧
        RegsPreserved tmInnerClob u2 u3 ∧ ∀ a, u3.getMem a = u2.getMem a)
    (w0Base pos : Nat) (hw0 : w0Base < 2 ^ 40) (left right : Node)
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1b7c + 4 * loHP))
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 w0Base)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 pos)
    (hl0 : s.getReg .x14 = nodeLo0 left) (hl1 : s.getReg .x15 = nodeLo1 left)
    (hl2 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit left))
    (hr0 : s.getReg .x28 = nodeLo0 right) (hr1 : s.getReg .x29 = nodeLo1 right)
    (hr2 : s.getReg .x30 = BitVec.ofNat 64 (nodeHiBit right)) :
    SimRun signImage s (HashSpec.query (pairQuery w0Base pos left right)) 39
      (fun t ans c =>
        t.pc = BitVec.ofNat 64 (0x1b7c + 4 * (loHP + 4)) ∧
        t.getReg .x14 = nodeLo0 (chainNodeOf ans) ∧
        t.getReg .x15 = nodeLo1 (chainNodeOf ans) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (chainNodeOf ans)) ∧
        RegsPreserved tmInnerClob s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
        c.steps ≤ 39 ∧ c.cycles ≤ 41 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1) := by
  have hjal1 := tm_jal_ra_at (lo := loHP) (w := wHP) (off := offHP) (by omega) hwHP hdHP s hpc
  set u1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 offHP) with hu1
  have hu1pc : u1.pc = SG_PC_hash_pair := by
    change s.pc + signExtend21 offHP = SG_PC_hash_pair; rw [hpc, hpcHP]
  have hu1_reg : ∀ r, r ≠ .x1 → u1.getReg r = s.getReg r := fun r hr => by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hret1 : (s.pc + 4#64) &&& ~~~1#64 = BitVec.ofNat 64 (0x1b7c + 4 * (loHP + 1)) := by
    rw [hpc]
    have h4 : BitVec.ofNat 64 (0x1b7c + 4 * loHP) + 4#64 = BitVec.ofNat 64 (0x1b7c + 4 * (loHP + 1)) := by
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    rw [h4]
    exact bv_and_not1_even (by omega)
  have hhp := hashPair_spec Base.codeAt_hashPair_sign u1 hu1pc w0Base pos hw0 left right
    (by rw [hu1_reg .x10 (by decide), ha0]) (by rw [hu1_reg .x11 (by decide), ha1])
    (by rw [hu1_reg .x14 (by decide), hl0]) (by rw [hu1_reg .x15 (by decide), hl1])
    (by rw [hu1_reg .x16 (by decide), hl2]) (by rw [hu1_reg .x28 (by decide), hr0])
    (by rw [hu1_reg .x29 (by decide), hr1]) (by rw [hu1_reg .x30 (by decide), hr2])
  have hhp' : SimRun signImage s (HashSpec.query (pairQuery w0Base pos left right)) 21
      (fun u2 ans c =>
        (u2.pc = BitVec.ofNat 64 (0x1b7c + 4 * (loHP + 1)) ∧
         u2.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
         u2.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
         u2.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
         u2.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
         RegsPreserved tmInnerClob s u2 ∧
         MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s u2) ∧
        c.steps ≤ 21 ∧ c.cycles ≤ 20 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1) := by
    refine (SimRun.steps_then hjal1 hhp).conseq (le_refl _) ?_
    rintro u2 ans c ⟨c', ⟨hu2pc, hm0, hm1, hm2, hm3, hregsHP, hmemHP, rfl⟩, _, rfl⟩ _
    have hu1p : RegsPreserved [.x1] s u1 := fun r hr => hu1_reg r (by intro h; subst h; simp at hr)
    have hhpSub : ∀ r, r ∈ hashPairClob → r ∈ tmInnerClob := by unfold hashPairClob tmInnerClob; decide
    have hregs02 : RegsPreserved tmInnerClob s u2 :=
      hu1p.trans hregsHP (by unfold tmInnerClob; decide) hhpSub
    have hu2pc' : u2.pc = BitVec.ofNat 64 (0x1b7c + 4 * (loHP + 1)) := by
      rw [hu2pc, hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; exact hret1
    refine ⟨⟨hu2pc', hm0, hm1, hm2, hm3, hregs02, fun a ha => ?_⟩,
      by simp [ExecCost.add], by simp [ExecCost.add]; omega, by simp [ExecCost.add], by simp [ExecCost.add]⟩
    rw [hmemHP a ha, hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  refine (simRun_bind_cost hhp' (m₂ := 18) (y₂ := 21) (b₂ := 0) (k₂ := 0)
    (Q := fun t ans =>
      t.pc = BitVec.ofNat 64 (0x1b7c + 4 * (loHP + 4)) ∧
      t.getReg .x14 = nodeLo0 (chainNodeOf ans) ∧
      t.getReg .x15 = nodeLo1 (chainNodeOf ans) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (chainNodeOf ans)) ∧
      RegsPreserved tmInnerClob s t ∧
      MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t)
    fun u2 ans ⟨hu2pc, hm0, hm1, hm2, hm3, hregs02, hmem02⟩ => by
    obtain ⟨u3, hstHA, hu3pc, hu3_10, hu3_11, hregs23, hmem23⟩ := hHA u2 hu2pc
    have hjal2 := tm_jal_ra_at (lo := loHP + 3) (w := wHR) (off := offHR) (by omega) hwHR hdHR u3 hu3pc
    set u4 := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 offHR) with hu4
    have hu4pc : u4.pc = SG_PC_hout_red := by change u3.pc + signExtend21 offHR = _; rw [hu3pc, hpcHR]
    have hu4_reg : ∀ r, r ≠ .x1 → u4.getReg r = u3.getReg r := fun r hr => by
      rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
    obtain ⟨u5, hstHR, hu5pc, hu5_14, hu5_15, hu5_16, hregsHR, hmemHR⟩ :=
      houtRed_chain_spec Base.codeAt_houtRed_sign u4 hu4pc ans
        (by rw [hu4, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem23, hm0])
        (by rw [hu4, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem23, hm1])
        (by rw [hu4, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem23, hm2])
        (by rw [hu4_reg .x10 (by decide), hu3_10])
        (by rw [hu4_reg .x11 (by decide), hu3_11])
    have hu5pc' : u5.pc = BitVec.ofNat 64 (0x1b7c + 4 * (loHP + 4)) := by
      rw [hu5pc, hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu3pc]
      have h4 : BitVec.ofNat 64 (0x1b7c + 4 * (loHP + 3)) + 4#64 = BitVec.ofNat 64 (0x1b7c + 4 * (loHP + 4)) := by
        rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
      rw [h4]
      exact bv_and_not1_even (by omega)
    have hu4p : RegsPreserved [.x1] u3 u4 := fun r hr => hu4_reg r (by intro h; subst h; simp at hr)
    have hhrSub : ∀ r, r ∈ houtRedClob → r ∈ tmInnerClob := by unfold houtRedClob tmInnerClob; decide
    have hregs25 : RegsPreserved tmInnerClob u2 u5 :=
      hregs23.trans (hu4p.trans hregsHR (by unfold tmInnerClob; decide) hhrSub) (fun _ h => h) (fun _ h => h)
    have hstAll : Steps signImage u2 18 21 u5 := Steps.of_eq ((hstHA.trans hjal2).trans hstHR) rfl rfl
    refine (SimRun.of_steps_val ans hstAll).conseq (le_refl _) ?_
    rintro t _ c' ⟨rfl, rfl, rfl⟩ _
    exact ⟨⟨hu5pc', hu5_14, hu5_15, hu5_16, hregs02.trans hregs25 (fun _ h => h) (fun _ h => h),
      fun a ha => by rw [hmemHR a, hu4, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem23 a, hmem02 a ha]⟩,
      by decide, by decide, rfl, rfl⟩).conseq (by decide)
      fun t ans c ⟨⟨hpc', hr14, hr15, hr16, hrg, hmm⟩, hst, hcyc, hblk, hcal⟩ _ =>
      ⟨hpc', hr14, hr15, hr16, hrg, hmm, by omega, by omega, by simpa using hblk, by simpa using hcal⟩

private theorem w0FtsGuard_idx1 (s j who : Nat)
    (hs : s < 32) (hj : j < 8) (hwho : who < 512) :
    (((BitVec.ofNat 64 (TAG_FTS_GUARD + s * 2 ^ 8 + j * 2 ^ 13 + 2 ^ 26)) |||
      (BitVec.ofNat 64 who <<< 16))) =
    BitVec.ofNat 64 (w0FtsGuard s j who 1) := by
  have hp8 : (2 : Nat) ^ 8 = 256 := rfl
  have hp13 : (2 : Nat) ^ 13 = 8192 := rfl
  have hp16 : (2 : Nat) ^ 16 = 65536 := rfl
  have hp26 : (2 : Nat) ^ 26 = 67108864 := rfl
  have hp64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have htag : TAG_FTS_GUARD = 3 := rfl
  have h1 : BitVec.ofNat 64 (TAG_FTS_GUARD + s * 2 ^ 8 + j * 2 ^ 13 + 2 ^ 26) =
      (((BitVec.ofNat 64 TAG_FTS_GUARD ||| (BitVec.ofNat 64 s <<< 8)) |||
        (BitVec.ofNat 64 j <<< 13)) ||| (BitVec.ofNat 64 1 <<< 26)) := by
    simp only [htag]
    rw [bv_or_shift_eq_add (by decide) (by decide) (by omega)]
    rw [bv_or_shift_eq_add (by omega) (by decide) (by omega)]
    rw [bv_or_shift_eq_add (by omega) (by decide) (by omega)]
    simp [hp8, hp13, hp26]
  rw [h1, bv_or_right_comm]
  exact w0FtsGuard_bv s j who 1 hs hj hwho (by decide)

private theorem w0FtsNode_zero_pidx (s j who : Nat)
    (hs : s < 32) (hj : j < 8) (hwho : who < 512) :
    ((BitVec.ofNat 64 (TAG_FTS_NODE + s * 2 ^ 8 + j * 2 ^ 13)) |||
      (BitVec.ofNat 64 who <<< 24)) =
    BitVec.ofNat 64 (w0FtsNode s j who 0) := by
  have hp8 : (2 : Nat) ^ 8 = 256 := rfl
  have hp13 : (2 : Nat) ^ 13 = 8192 := rfl
  have hp64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have htag : TAG_FTS_NODE = 4 := rfl
  have h1 : BitVec.ofNat 64 (TAG_FTS_NODE + s * 2 ^ 8 + j * 2 ^ 13) =
      ((BitVec.ofNat 64 TAG_FTS_NODE ||| (BitVec.ofNat 64 s <<< 8)) |||
        (BitVec.ofNat 64 j <<< 13)) := by
    simp only [htag]
    rw [bv_or_shift_eq_add (by decide) (by decide) (by omega)]
    rw [bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  have hz : ∀ x : Word, x ||| (BitVec.ofNat 64 0 <<< 36) = x := fun x => by simp
  rw [h1, ← hz (_ ||| (BitVec.ofNat 64 who <<< 24))]
  exact w0FtsNode_bv s j who 0 hs hj hwho (by decide)

private theorem bv_shl1_ebuf_off (idx off : Nat) (hidx : idx < 8) (hoff : off ≤ 16) :
    ((BitVec.ofNat 64 idx <<< 1) <<< 5) + BitVec.ofNat 64 (5120 + off) = ebufAddr (2 * idx) + BitVec.ofNat 64 off := by
  unfold ebufAddr; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : idx * 2 ^ 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : idx * 2 ^ 1 * 2 ^ 5 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 5120 + off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 0x1400 + 32 * (2 * idx) < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
  omega

private theorem bv_twoj1_ebuf_off (j off : Nat) (hj : j < 2) (hoff : off ≤ 16) :
    ((BitVec.ofNat 64 (2 * j) + 1#64) <<< 5) + BitVec.ofNat 64 (5120 + off) =
      ebufAddr (2 * j + 1) + BitVec.ofNat 64 off := by
  unfold ebufAddr; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : 2 * j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * j + 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (2 * j + 1) * 2 ^ 5 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 5120 + off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 0x1400 + 32 * (2 * j + 1) < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
  omega

private theorem bv_jplus4_ebuf_off (j off : Nat) (hj : j < 2) (hoff : off ≤ 16) :
    ((BitVec.ofNat 64 j + 4#64) <<< 5) + BitVec.ofNat 64 (5120 + off) =
      ebufAddr (4 + j) + BitVec.ofNat 64 off := by
  unfold ebufAddr; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : j + 4 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (j + 4) * 2 ^ 5 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 5120 + off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 0x1400 + 32 * (4 + j) < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
  omega

private theorem bv_who_rcur_off (who off : Nat) (hwho : who < 512) (hoff : off ≤ 16) :
    (BitVec.ofNat 64 who <<< 5) + BitVec.ofNat 64 (32768 + off) =
      rcurAddr who + BitVec.ofNat 64 off := by
  unfold rcurAddr; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : who < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : who * 2 ^ 5 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 32768 + off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 0x8000 + 32 * who < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
  omega

private theorem tmJ1Left_spec
    (pos who15 x15 who j : Nat) (cw : Cw3) (lt : Node)
    (hpos : pos < 2 ^ 37) (hx : x15 < 4) (hwho15 : who15 < 512) (hwho : who < 512) (hj : j < 2)
    (hcw0 : cw 0 ≤ 7) (hcw1 : cw 1 ≤ 7) (hcw2 : cw 2 ≤ 11) (hltCh : InChain lt)
    (spT : Word) (hspLo : 0x10000 + 48 ≤ spT.toNat) (hspHi : spT.toNat ≤ RODATA_LO) (hspAl : spT.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = 0x1cf4#64) (hsp : s.getReg .x2 = spT)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 pos) (hx8 : s.getReg .x8 = BitVec.ofNat 64 x15)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 who15) (hx18 : s.getReg .x18 = (packCw3 cw).zeroExtend 64)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 who) (hx20 : s.getReg .x20 = BitVec.ofNat 64 j)
    (hlt : EbufSlotAt s (2 * j) lt) :
    SimRun signImage s
      (ftsGuardWithSave pos S_TERM 1 who (2 * j) CAPS_TERM_1 false
        (if who = who15 ∧ x15 ^^^ 1 = 2 * j then some (cw 1) else none) lt) 282
      (fun u3 gr c =>
        (u3.pc = 0x1d5c#64 ∧
         u3.getReg .x2 = spT ∧
         u3.getReg .x4 = BitVec.ofNat 64 pos ∧
         u3.getReg .x8 = BitVec.ofNat 64 x15 ∧
         u3.getReg .x9 = BitVec.ofNat 64 who15 ∧
         u3.getReg .x18 = s.getReg .x18 ∧
         u3.getReg .x19 = BitVec.ofNat 64 who ∧
         u3.getReg .x20 = BitVec.ofNat 64 j ∧
         u3.getReg .x21 = BitVec.ofNat 64 (2 * j) ∧
         u3.getReg .x14 = nodeLo0 gr.1 ∧
         u3.getReg .x15 = nodeLo1 gr.1 ∧
         u3.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gr.1) ∧
         InChain gr.1 ∧
         (∀ m, gr.2 = some m → InChain m) ∧
         RegsPreserved tmJ1InnerClob s u3 ∧
         (if who = who15 ∧ x15 ^^^ 1 = 2 * j then ∃ mid, gr.2 = some mid ∧ NarrSlotAt u3 5 mid else gr.2 = none) ∧
         MemEqOutside
           (if who = who15 ∧ x15 ^^^ 1 = 2 * j then
              [(0x1000, 0x1040), (0x1200, 0x1220), (0x20A0, 0x20C0), (spT.toNat - 48, spT.toNat)]
            else [(0x1000, 0x1040), (0x1200, 0x1220)]) s u3) ∧
        c.steps ≤ 282 ∧ c.cycles ≤ 296 + 7 * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 7 ∧ c.calls = 7) := by
  have hpk := packCw3_zeroExtend cw (by omega) (by omega) (by omega)
  have hcw1ext := cw3_byte_extract cw (by omega) (by omega) (by omega) 1 (by decide)
  have hsub0 : CodeAt signImage 0x1cf4#64 tmBlkJ1LeftPre := tm_code_sub (lo := 94) (len := 25) (by decide)
  have hvalEbuf : ∀ off, off ≤ 16 → off % 8 = 0 →
      accessValid (ebufAddr (2 * j) + BitVec.ofNat 64 off) 8 = true := by
    intro off hoff hal; refine accessValid_of_nat _ 8 ?_ ?_
    · rw [ebufAddr_add_toNat (2 * j) off (by omega) (by omega)]; unfold MEMORY_BYTES; omega
    · rw [ebufAddr_add_toNat (2 * j) off (by omega) (by omega)]; omega
  have hobl0 : tmSymJ1LeftPre.res.obligs s := by
    have hv0 : accessValid (ebufAddr (2 * j) + BitVec.ofNat 64 0) 8 = true := hvalEbuf 0 (by decide) (by decide)
    have hv8 : accessValid (ebufAddr (2 * j) + BitVec.ofNat 64 8) 8 = true := hvalEbuf 8 (by decide) (by decide)
    have hv16 : accessValid (ebufAddr (2 * j) + BitVec.ofNat 64 16) 8 = true := hvalEbuf 16 (by decide) (by decide)
    simp only [Result.obligs, tmSymJ1LeftPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hx20, show (1#64 : Word).toNat % 64 = 1 from rfl, show (5#64 : Word).toNat % 64 = 5 from rfl,
      bv_shl1_ebuf_off j 0 (by omega) (by decide),
      bv_shl1_ebuf_off j 8 (by omega) (by decide),
      bv_shl1_ebuf_off j 16 (by omega) (by decide)]
    simp only [hv0, hv8, hv16, true_and, and_true]
  have hst0 : Steps signImage s 25 25 (tmSymJ1LeftPre.res.st.toState s (tmSymJ1LeftPre.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound tmSymJ1LeftPre hsub0 s hpc hobl0) rfl rfl
  set u1 := tmSymJ1LeftPre.res.st.toState s (tmSymJ1LeftPre.res.pc.eval s) with hu1
  have hu1pc : u1.pc = 0x1d58#64 := by simp only [hu1, SymState.toState_pc, tmSymJ1LeftPre.res, E.eval]
  have hregs01 : RegsPreserved tmJ1InnerClob s u1 := SymState.regsPreserved tmPresJ1LeftPre s _
  have hmem01 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil tmNilJ1LeftPre s _
  have h2j : (BitVec.ofNat 64 j <<< 1) = BitVec.ofNat 64 (2 * j) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 2 * j < 2 ^ 64)]
    omega
  have hu1_21 : u1.getReg .x21 = BitVec.ofNat 64 (2 * j) := by
    simp only [hu1, SymState.toState_getReg, tmSymJ1LeftPre.res, RegFile.get, E.eval, BinOp.eval,
      show (1#64 : Word).toNat % 64 = 1 from rfl, hx20, h2j]
  have hu1_14 : u1.getReg .x14 = nodeLo0 lt := by
    simp only [hu1, SymState.toState_getReg, tmSymJ1LeftPre.res, RegFile.get, E.eval, BinOp.eval,
      show (1#64 : Word).toNat % 64 = 1 from rfl, show (5#64 : Word).toNat % 64 = 5 from rfl, hx20,
      bv_shl1_ebuf_off j 0 (by omega) (by decide)]
    simpa [BitVec.add_zero] using hlt.1
  have hu1_15 : u1.getReg .x15 = nodeLo1 lt := by
    simp only [hu1, SymState.toState_getReg, tmSymJ1LeftPre.res, RegFile.get, E.eval, BinOp.eval,
      show (1#64 : Word).toNat % 64 = 1 from rfl, show (5#64 : Word).toNat % 64 = 5 from rfl, hx20,
      bv_shl1_ebuf_off j 8 (by omega) (by decide)]
    exact hlt.2.1
  have hu1_16 : u1.getReg .x16 = BitVec.ofNat 64 (nodeHiBit lt) := by
    simp only [hu1, SymState.toState_getReg, tmSymJ1LeftPre.res, RegFile.get, E.eval, BinOp.eval,
      show (1#64 : Word).toNat % 64 = 1 from rfl, show (5#64 : Word).toNat % 64 = 5 from rfl, hx20,
      bv_shl1_ebuf_off j 16 (by omega) (by decide)]
    exact hlt.2.2
  have hx15xor : x15 ^^^ 1 < 4 := by
    rcases show x15 = 0 ∨ x15 = 1 ∨ x15 = 2 ∨ x15 = 3 by omega with rfl | rfl | rfl | rfl <;> decide
  have hu1_13 : u1.getReg .x13 = BitVec.ofNat 64 (if decide (who = who15 ∧ x15 ^^^ 1 = 2 * j) then 1 else 0) := by
    simp only [hu1, SymState.toState_getReg, tmSymJ1LeftPre.res, RegFile.get, E.eval, BinOp.eval,
      show (1#64 : Word).toNat % 64 = 1 from rfl,
      hx8, hx20, hx19, hx9, h2j, bv_xor_one_ofNat (by omega : x15 < 2 ^ 64)]
    rw [BitVec.or_comm]
    exact bv_ult_or_one_eq (by omega : who < 2 ^ 64) (by omega : who15 < 2 ^ 64)
      (by omega : x15 ^^^ 1 < 2 ^ 64) (by omega : 2 * j < 2 ^ 64)
  have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 (cw 1) := by
    simp only [hu1, SymState.toState_getReg, tmSymJ1LeftPre.res, RegFile.get, E.eval, BinOp.eval, hx18, hpk]
    simpa [show (⟨1, (by decide : 1 < 3)⟩ : Fin 3) = 1 from rfl] using hcw1ext
  have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (w0FtsGuard S_TERM 1 who (2 * j)) := by
    simp only [hu1, SymState.toState_getReg, tmSymJ1LeftPre.res, RegFile.get, E.eval, BinOp.eval,
      show (1#64 : Word).toNat % 64 = 1 from rfl, hx19, hx20, h2j]
    have hpre : (0x3003#64 : Word) =
        ((BitVec.ofNat 64 TAG_FTS_GUARD) ||| (BitVec.ofNat 64 S_TERM <<< 8)) ||| (BitVec.ofNat 64 1 <<< 13) := rfl
    rw [hpre]
    exact w0FtsGuard_bv S_TERM 1 who (2 * j) (by unfold S_TERM; decide) (by decide) hwho (by omega)
  have hjal1 := tm_jal_ra_at (lo := 119) (w := 0xd41ff0ef#32) (off := 0x1ffd40#21) (by decide)
    (by decide) rfl u1 hu1pc
  set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1ffd40#21) with hu2
  have hu2pc : u2.pc = SG_PC_fts_guard_opt := by
    change u1.pc + signExtend21 0x1ffd40#21 = SG_PC_fts_guard_opt; rw [hu1pc, SG_PC_fts_guard_opt]; decide
  have hu2_reg : ∀ r, r ≠ .x1 → u2.getReg r = u1.getReg r := fun r hr => by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hmem02 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem01]
  have hfgo := ftsGuardOpt_wire_spec S_TERM 1 who (2 * j) pos CAPS_TERM_1 (cw 1) 5 false
    (decide (who = who15 ∧ x15 ^^^ 1 = 2 * j)) lt (by unfold S_TERM; decide) (by decide) hwho (by omega)
    (by unfold CAPS_TERM_1; decide) hcw1 (by decide) spT (by omega) hspHi hspAl u2 hu2pc
    (by rw [hu2_reg .x2 (by decide)]; exact (hregs01 .x2 (by unfold tmJ1InnerClob tmInnerClob; decide)).trans hsp)
    (by rw [hu2_reg .x10 (by decide), hu1_10])
    (by rw [hu2_reg .x11 (by decide)]; simp only [hu1, SymState.toState_getReg, tmSymJ1LeftPre.res, RegFile.get, E.eval, hx4])
    (by rw [hu2_reg .x12 (by decide)]; simp only [hu1, SymState.toState_getReg, tmSymJ1LeftPre.res, RegFile.get, E.eval]; unfold CAPS_TERM_1; rfl)
    (by rw [hu2_reg .x13 (by decide), hu1_13]) (by rw [hu2_reg .x14 (by decide), hu1_14])
    (by rw [hu2_reg .x15 (by decide), hu1_15]) (by rw [hu2_reg .x16 (by decide), hu1_16])
    (by rw [hu2_reg .x17 (by decide)]; simp only [hu1, SymState.toState_getReg, tmSymJ1LeftPre.res, RegFile.get, E.eval]; rfl)
    (by rw [hu2_reg .x5 (by decide), hu1_5])
    (by rw [hu2_reg .x6 (by decide)]; simp only [hu1, SymState.toState_getReg, tmSymJ1LeftPre.res, RegFile.get, E.eval])
  have heqS : (if (decide (who = who15 ∧ x15 ^^^ 1 = 2 * j)) = true then some (cw 1) else none) =
      (if who = who15 ∧ x15 ^^^ 1 = 2 * j then some (cw 1) else none) := by
    by_cases h : who = who15 ∧ x15 ^^^ 1 = 2 * j <;> simp [h]
  rw [← heqS]
  refine (SimRun.steps_then (hst0.trans hjal1) hfgo).conseq (by unfold CAPS_TERM_1; decide) ?_
  rintro u3 gr c ⟨c', ⟨hu3pc, hu3_14, hu3_15, hu3_16, _, hCh, hregsF, hmemF, hst', hcyc', hblk', hcal'⟩, _, rfl⟩ _
  have hfgoSub : ∀ r, r ∈ ftsGuardOptClob → r ∈ tmJ1InnerClob := by unfold ftsGuardOptClob tmJ1InnerClob tmInnerClob; decide
  have hu2p : RegsPreserved [.x1] u1 u2 := fun r hr => hu2_reg r (by intro h; subst h; simp at hr)
  have hregs03 : RegsPreserved tmJ1InnerClob s u3 :=
    hregs01.trans (hu2p.trans hregsF (by unfold tmJ1InnerClob tmInnerClob; decide) hfgoSub) (fun _ h => h) (fun _ h => h)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hu3_14, hu3_15, hu3_16, (hCh rfl hltCh).1, (hCh rfl hltCh).2,
    hregs03, ?_, ?_⟩,
    by change 25 + 1 + c'.steps ≤ _; unfold CAPS_TERM_1 at hst'; omega,
    by change 25 + 1 + c'.cycles ≤ _; unfold CAPS_TERM_1 at hcyc'; omega,
    by simp [ExecCost.add, hblk', CAPS_TERM_1],
    by simp [ExecCost.add, hcal', CAPS_TERM_1]⟩
  · rw [hu3pc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc]; decide
  · exact (hregs03 .x2 (by unfold tmJ1InnerClob tmInnerClob; decide)).trans hsp
  · exact (hregs03 .x4 (by unfold tmJ1InnerClob tmInnerClob; decide)).trans hx4
  · exact (hregs03 .x8 (by unfold tmJ1InnerClob tmInnerClob; decide)).trans hx8
  · exact (hregs03 .x9 (by unfold tmJ1InnerClob tmInnerClob; decide)).trans hx9
  · exact hregs03 .x18 (by unfold tmJ1InnerClob tmInnerClob; decide)
  · exact (hregs03 .x19 (by unfold tmJ1InnerClob tmInnerClob; decide)).trans hx19
  · exact (hregs03 .x20 (by unfold tmJ1InnerClob tmInnerClob; decide)).trans hx20
  · exact (hregsF .x21 (by unfold ftsGuardOptClob; decide)).trans ((hu2_reg .x21 (by decide)).trans hu1_21)
  · by_cases h : who = who15 ∧ x15 ^^^ 1 = 2 * j <;> simp [h] at hmemF ⊢; exact hmemF.1; exact hmemF.1
  · by_cases h : who = who15 ∧ x15 ^^^ 1 = 2 * j <;> simp [h] at hmemF ⊢
    · exact fun a ha => (hmemF.2 a ha).trans (hmem02 a)
    · exact fun a ha => (hmemF.2 a ha).trans (hmem02 a)

private theorem tmJ1Right_spec
    (pos who15 x15 who j : Nat) (cw : Cw3) (gl rt : Node)
    (hpos : pos < 2 ^ 37) (hx : x15 < 4) (hwho15 : who15 < 512) (hwho : who < 512) (hj : j < 2)
    (hcw0 : cw 0 ≤ 7) (hcw1 : cw 1 ≤ 7) (hcw2 : cw 2 ≤ 11) (hrtCh : InChain rt)
    (spT : Word) (hspLo : 0x10000 + 48 ≤ spT.toNat) (hspHi : spT.toNat ≤ RODATA_LO) (hspAl : spT.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = 0x1d5c#64) (hsp : s.getReg .x2 = spT)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 pos) (hx8 : s.getReg .x8 = BitVec.ofNat 64 x15)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 who15) (hx18 : s.getReg .x18 = (packCw3 cw).zeroExtend 64)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 who) (hx20 : s.getReg .x20 = BitVec.ofNat 64 j)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 (2 * j))
    (hgl0 : s.getReg .x14 = nodeLo0 gl) (hgl1 : s.getReg .x15 = nodeLo1 gl)
    (hgl2 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gl))
    (hrt : EbufSlotAt s (2 * j + 1) rt) :
    SimRun signImage s
      (ftsGuardWithSave pos S_TERM 1 who (2 * j + 1) CAPS_TERM_1 false
        (if who = who15 ∧ x15 ^^^ 1 = 2 * j + 1 then some (cw 1) else none) rt) 285
      (fun u6 gr c =>
        (u6.pc = 0x1dd0#64 ∧
         u6.getReg .x2 = spT ∧
         u6.getReg .x4 = BitVec.ofNat 64 pos ∧
         u6.getReg .x8 = BitVec.ofNat 64 x15 ∧
         u6.getReg .x9 = BitVec.ofNat 64 who15 ∧
         u6.getReg .x18 = s.getReg .x18 ∧
         u6.getReg .x19 = BitVec.ofNat 64 who ∧
         u6.getReg .x20 = BitVec.ofNat 64 j ∧
         u6.getReg .x24 = nodeLo0 gl ∧
         u6.getReg .x25 = nodeLo1 gl ∧
         u6.getReg .x26 = BitVec.ofNat 64 (nodeHiBit gl) ∧
         u6.getReg .x14 = nodeLo0 gr.1 ∧
         u6.getReg .x15 = nodeLo1 gr.1 ∧
         u6.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gr.1) ∧
         InChain gr.1 ∧
         (∀ m, gr.2 = some m → InChain m) ∧
         RegsPreserved tmJ1InnerClob s u6 ∧
         (if who = who15 ∧ x15 ^^^ 1 = 2 * j + 1 then ∃ mid, gr.2 = some mid ∧ NarrSlotAt u6 5 mid else gr.2 = none) ∧
         MemEqOutside
           (if who = who15 ∧ x15 ^^^ 1 = 2 * j + 1 then
              [(0x1000, 0x1040), (0x1200, 0x1220), (0x20A0, 0x20C0), (spT.toNat - 48, spT.toNat)]
            else [(0x1000, 0x1040), (0x1200, 0x1220)]) s u6) ∧
        c.steps ≤ 285 ∧ c.cycles ≤ 299 + 7 * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 7 ∧ c.calls = 7) := by
  have hpk := packCw3_zeroExtend cw (by omega) (by omega) (by omega)
  have hcw1ext := cw3_byte_extract cw (by omega) (by omega) (by omega) 1 (by decide)
  have hsub0 : CodeAt signImage 0x1d5c#64 tmBlkJ1RightPre := tm_code_sub (lo := 120) (len := 28) (by decide)
  have hvalEbuf : ∀ off, off ≤ 16 → off % 8 = 0 →
      accessValid (ebufAddr (2 * j + 1) + BitVec.ofNat 64 off) 8 = true := by
    intro off hoff hal; refine accessValid_of_nat _ 8 ?_ ?_
    · rw [ebufAddr_add_toNat (2 * j + 1) off (by omega) (by omega)]; unfold MEMORY_BYTES; omega
    · rw [ebufAddr_add_toNat (2 * j + 1) off (by omega) (by omega)]; omega
  have hobl0 : tmSymJ1RightPre.res.obligs s := by
    have hv0 : accessValid (ebufAddr (2 * j + 1) + BitVec.ofNat 64 0) 8 = true := hvalEbuf 0 (by decide) (by decide)
    have hv8 : accessValid (ebufAddr (2 * j + 1) + BitVec.ofNat 64 8) 8 = true := hvalEbuf 8 (by decide) (by decide)
    have hv16 : accessValid (ebufAddr (2 * j + 1) + BitVec.ofNat 64 16) 8 = true := hvalEbuf 16 (by decide) (by decide)
    simp only [Result.obligs, tmSymJ1RightPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hx21, show (5#64 : Word).toNat % 64 = 5 from rfl,
      bv_twoj1_ebuf_off j 0 hj (by decide), bv_twoj1_ebuf_off j 8 hj (by decide), bv_twoj1_ebuf_off j 16 hj (by decide)]
    simp only [hv0, hv8, hv16, true_and, and_true]
  have hst0 : Steps signImage s 28 28 (tmSymJ1RightPre.res.st.toState s (tmSymJ1RightPre.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound tmSymJ1RightPre hsub0 s hpc hobl0) rfl rfl
  set u4 := tmSymJ1RightPre.res.st.toState s (tmSymJ1RightPre.res.pc.eval s) with hu4
  have hu4pc : u4.pc = 0x1dcc#64 := by simp only [hu4, SymState.toState_pc, tmSymJ1RightPre.res, E.eval]
  have hregs04 : RegsPreserved tmJ1InnerClob s u4 := SymState.regsPreserved tmPresJ1RightPre s _
  have hmem04 : ∀ a, u4.getMem a = s.getMem a := SymState.memEq_of_nil tmNilJ1RightPre s _
  have hinc21 : BitVec.ofNat 64 (2 * j) + 1#64 = BitVec.ofNat 64 (2 * j + 1) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hu4_24 : u4.getReg .x24 = nodeLo0 gl := by simp only [hu4, SymState.toState_getReg, tmSymJ1RightPre.res, RegFile.get, E.eval, hgl0]
  have hu4_25 : u4.getReg .x25 = nodeLo1 gl := by simp only [hu4, SymState.toState_getReg, tmSymJ1RightPre.res, RegFile.get, E.eval, hgl1]
  have hu4_26 : u4.getReg .x26 = BitVec.ofNat 64 (nodeHiBit gl) := by simp only [hu4, SymState.toState_getReg, tmSymJ1RightPre.res, RegFile.get, E.eval, hgl2]
  have hu4_14 : u4.getReg .x14 = nodeLo0 rt := by
    simp only [hu4, SymState.toState_getReg, tmSymJ1RightPre.res, RegFile.get, E.eval, BinOp.eval,
      show (5#64 : Word).toNat % 64 = 5 from rfl, hx21, bv_twoj1_ebuf_off j 0 hj (by decide)]
    simpa [BitVec.add_zero] using hrt.1
  have hu4_15 : u4.getReg .x15 = nodeLo1 rt := by
    simp only [hu4, SymState.toState_getReg, tmSymJ1RightPre.res, RegFile.get, E.eval, BinOp.eval,
      show (5#64 : Word).toNat % 64 = 5 from rfl, hx21, bv_twoj1_ebuf_off j 8 hj (by decide)]
    exact hrt.2.1
  have hu4_16 : u4.getReg .x16 = BitVec.ofNat 64 (nodeHiBit rt) := by
    simp only [hu4, SymState.toState_getReg, tmSymJ1RightPre.res, RegFile.get, E.eval, BinOp.eval,
      show (5#64 : Word).toNat % 64 = 5 from rfl, hx21, bv_twoj1_ebuf_off j 16 hj (by decide)]
    exact hrt.2.2
  have hx15xor : x15 ^^^ 1 < 4 := by
    rcases show x15 = 0 ∨ x15 = 1 ∨ x15 = 2 ∨ x15 = 3 by omega with rfl | rfl | rfl | rfl <;> decide
  have hu4_13 : u4.getReg .x13 = BitVec.ofNat 64 (if decide (who = who15 ∧ x15 ^^^ 1 = 2 * j + 1) then 1 else 0) := by
    simp only [hu4, SymState.toState_getReg, tmSymJ1RightPre.res, RegFile.get, E.eval, BinOp.eval,
      hx8, hx21, hx19, hx9, hinc21, bv_xor_one_ofNat (by omega : x15 < 2 ^ 64)]
    rw [BitVec.or_comm]
    simpa using bv_ult_or_one_eq (by omega : who < 2 ^ 64) (by omega : who15 < 2 ^ 64)
      (by omega : x15 ^^^ 1 < 2 ^ 64) (by omega : 2 * j + 1 < 2 ^ 64)
  have hu4_5 : u4.getReg .x5 = BitVec.ofNat 64 (cw 1) := by
    simp only [hu4, SymState.toState_getReg, tmSymJ1RightPre.res, RegFile.get, E.eval, BinOp.eval, hx18, hpk]
    simpa [show (⟨1, (by decide : 1 < 3)⟩ : Fin 3) = 1 from rfl] using hcw1ext
  have hu4_10 : u4.getReg .x10 = BitVec.ofNat 64 (w0FtsGuard S_TERM 1 who (2 * j + 1)) := by
    simp only [hu4, SymState.toState_getReg, tmSymJ1RightPre.res, RegFile.get, E.eval, BinOp.eval, hx19, hx21, hinc21]
    have hpre : (0x3003#64 : Word) =
        ((BitVec.ofNat 64 TAG_FTS_GUARD) ||| (BitVec.ofNat 64 S_TERM <<< 8)) ||| (BitVec.ofNat 64 1 <<< 13) := rfl
    rw [hpre]
    exact w0FtsGuard_bv S_TERM 1 who (2 * j + 1) (by unfold S_TERM; decide) (by decide) hwho (by omega)
  have hjal1 := tm_jal_ra_at (lo := 148) (w := 0xccdff0ef#32) (off := 0x1ffccc#21) (by decide)
    (by decide) rfl u4 hu4pc
  set u5 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 0x1ffccc#21) with hu5
  have hu5pc : u5.pc = SG_PC_fts_guard_opt := by
    change u4.pc + signExtend21 0x1ffccc#21 = SG_PC_fts_guard_opt; rw [hu4pc, SG_PC_fts_guard_opt]; decide
  have hu5_reg : ∀ r, r ≠ .x1 → u5.getReg r = u4.getReg r := fun r hr => by
    rw [hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hmem05 : ∀ a, u5.getMem a = s.getMem a := fun a => by rw [hu5, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem04]
  have hfgo := ftsGuardOpt_wire_spec S_TERM 1 who (2 * j + 1) pos CAPS_TERM_1 (cw 1) 5 false
    (decide (who = who15 ∧ x15 ^^^ 1 = 2 * j + 1)) rt (by unfold S_TERM; decide) (by decide) hwho (by omega)
    (by unfold CAPS_TERM_1; decide) hcw1 (by decide) spT (by omega) hspHi hspAl u5 hu5pc
    (by rw [hu5_reg .x2 (by decide)]; exact (hregs04 .x2 (by unfold tmJ1InnerClob tmInnerClob; decide)).trans hsp)
    (by rw [hu5_reg .x10 (by decide), hu4_10])
    (by rw [hu5_reg .x11 (by decide)]; simp only [hu4, SymState.toState_getReg, tmSymJ1RightPre.res, RegFile.get, E.eval, hx4])
    (by rw [hu5_reg .x12 (by decide)]; simp only [hu4, SymState.toState_getReg, tmSymJ1RightPre.res, RegFile.get, E.eval]; unfold CAPS_TERM_1; rfl)
    (by rw [hu5_reg .x13 (by decide), hu4_13]) (by rw [hu5_reg .x14 (by decide), hu4_14])
    (by rw [hu5_reg .x15 (by decide), hu4_15]) (by rw [hu5_reg .x16 (by decide), hu4_16])
    (by rw [hu5_reg .x17 (by decide)]; simp only [hu4, SymState.toState_getReg, tmSymJ1RightPre.res, RegFile.get, E.eval]; rfl)
    (by rw [hu5_reg .x5 (by decide), hu4_5])
    (by rw [hu5_reg .x6 (by decide)]; simp only [hu4, SymState.toState_getReg, tmSymJ1RightPre.res, RegFile.get, E.eval])
  have heqS : (if (decide (who = who15 ∧ x15 ^^^ 1 = 2 * j + 1)) = true then some (cw 1) else none) =
      (if who = who15 ∧ x15 ^^^ 1 = 2 * j + 1 then some (cw 1) else none) := by
    by_cases h : who = who15 ∧ x15 ^^^ 1 = 2 * j + 1 <;> simp [h]
  rw [← heqS]
  refine (SimRun.steps_then (hst0.trans hjal1) hfgo).conseq (by unfold CAPS_TERM_1; decide) ?_
  rintro u6 gr c ⟨c', ⟨hu6pc, hu6_14, hu6_15, hu6_16, _, hCh, hregsF, hmemF, hst', hcyc', hblk', hcal'⟩, _, rfl⟩ _
  have hfgoSub : ∀ r, r ∈ ftsGuardOptClob → r ∈ tmJ1InnerClob := by unfold ftsGuardOptClob tmJ1InnerClob tmInnerClob; decide
  have hu5p : RegsPreserved [.x1] u4 u5 := fun r hr => hu5_reg r (by intro h; subst h; simp at hr)
  have hregs06 : RegsPreserved tmJ1InnerClob s u6 :=
    hregs04.trans (hu5p.trans hregsF (by unfold tmJ1InnerClob tmInnerClob; decide) hfgoSub) (fun _ h => h) (fun _ h => h)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hu6_14, hu6_15, hu6_16, (hCh rfl hrtCh).1, (hCh rfl hrtCh).2,
    hregs06, ?_, ?_⟩,
    by change 28 + 1 + c'.steps ≤ _; unfold CAPS_TERM_1 at hst'; omega,
    by change 28 + 1 + c'.cycles ≤ _; unfold CAPS_TERM_1 at hcyc'; omega,
    by simp [ExecCost.add, hblk', CAPS_TERM_1],
    by simp [ExecCost.add, hcal', CAPS_TERM_1]⟩
  · rw [hu6pc, hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu4pc]; decide
  · exact (hregs06 .x2 (by unfold tmJ1InnerClob tmInnerClob; decide)).trans hsp
  · exact (hregs06 .x4 (by unfold tmJ1InnerClob tmInnerClob; decide)).trans hx4
  · exact (hregs06 .x8 (by unfold tmJ1InnerClob tmInnerClob; decide)).trans hx8
  · exact (hregs06 .x9 (by unfold tmJ1InnerClob tmInnerClob; decide)).trans hx9
  · exact hregs06 .x18 (by unfold tmJ1InnerClob tmInnerClob; decide)
  · exact (hregs06 .x19 (by unfold tmJ1InnerClob tmInnerClob; decide)).trans hx19
  · exact (hregs06 .x20 (by unfold tmJ1InnerClob tmInnerClob; decide)).trans hx20
  · exact (hregsF .x24 (by unfold ftsGuardOptClob; decide)).trans ((hu5_reg .x24 (by decide)).trans hu4_24)
  · exact (hregsF .x25 (by unfold ftsGuardOptClob; decide)).trans ((hu5_reg .x25 (by decide)).trans hu4_25)
  · exact (hregsF .x26 (by unfold ftsGuardOptClob; decide)).trans ((hu5_reg .x26 (by decide)).trans hu4_26)
  · by_cases h : who = who15 ∧ x15 ^^^ 1 = 2 * j + 1 <;> simp [h] at hmemF ⊢; exact hmemF.1; exact hmemF.1
  · by_cases h : who = who15 ∧ x15 ^^^ 1 = 2 * j + 1 <;> simp [h] at hmemF ⊢
    · exact fun a ha => (hmemF.2 a ha).trans (hmem05 a)
    · exact fun a ha => (hmemF.2 a ha).trans (hmem05 a)

set_option maxHeartbeats 800000 in
private theorem tmJ1Pair_spec
    (pos who15 x15 who j : Nat) (cw : Cw3) (lt rt : Node)
    (hpos : pos < 2 ^ 37) (hx : x15 < 4) (hwho15 : who15 < 512) (hwho : who < 512) (hj : j < 2)
    (hcw0 : cw 0 ≤ 7) (hcw1 : cw 1 ≤ 7) (hcw2 : cw 2 ≤ 11) (hltCh : InChain lt) (hrtCh : InChain rt)
    (spT : Word) (hspLo : 0x10000 + 48 ≤ spT.toNat) (hspHi : spT.toNat ≤ RODATA_LO) (hspAl : spT.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = 0x1cf4#64) (hsp : s.getReg .x2 = spT)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 pos) (hx8 : s.getReg .x8 = BitVec.ofNat 64 x15)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 who15) (hx18 : s.getReg .x18 = (packCw3 cw).zeroExtend 64)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 who) (hx20 : s.getReg .x20 = BitVec.ofNat 64 j)
    (hlt : EbufSlotAt s (2 * j) lt) (hrt : EbufSlotAt s (2 * j + 1) rt) :
    SimRun signImage s
      (ftsMergePairM pos S_TERM 1 who j CAPS_TERM_1 false
        (if who = who15 then some (x15 ^^^ 1, cw 1) else none) lt rt) 630
      (fun t res c =>
        (t.pc = (if j + 1 < 2 then 0x1cf4#64 else 0x1e40#64) ∧
         t.getReg .x2 = spT ∧
         t.getReg .x4 = BitVec.ofNat 64 pos ∧
         t.getReg .x8 = BitVec.ofNat 64 x15 ∧
         t.getReg .x9 = BitVec.ofNat 64 who15 ∧
         t.getReg .x18 = s.getReg .x18 ∧
         t.getReg .x19 = BitVec.ofNat 64 who ∧
         t.getReg .x20 = BitVec.ofNat 64 (j + 1) ∧
         RegsPreserved tmPairClob s t ∧
         InChain res.1 ∧
         EbufSlotAt t (4 + j) res.1 ∧
         (if who = who15 ∧ x15 / 2 = j then
            ∃ n1, res.2 = some n1 ∧ InChain n1 ∧ NarrSlotAt t 5 n1
          else
            res.2 = none) ∧
         MemEqOutside
           (if who = who15 ∧ x15 / 2 = j then
              [(0x1000, 0x1040), (0x1200, 0x1220),
               (0x1400 + 32 * (4 + j), 0x1400 + 32 * (4 + j) + 32),
               (0x20A0, 0x20C0), (spT.toNat - 48, spT.toNat)]
            else
              [(0x1000, 0x1040), (0x1200, 0x1220),
               (0x1400 + 32 * (4 + j), 0x1400 + 32 * (4 + j) + 32)]) s t) ∧
        c.steps ≤ 630 ∧ c.cycles ≤ 660 + 15 * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 15 ∧ c.calls = 15) := by
  unfold ftsMergePairM
  simp only [save_pair_eq]
  have h1 := tmJ1Left_spec pos who15 x15 who j cw lt hpos hx hwho15 hwho hj hcw0 hcw1 hcw2 hltCh
    spT hspLo hspHi hspAl s hpc hsp hx4 hx8 hx9 hx18 hx19 hx20 hlt
  have h2 := simRun_bind_cost h1 (m₂ := 285) (y₂ := 299 + 7 * ORACLE_QUERY_RISCV_CYCLES) (b₂ := 7) (k₂ := 7)
    (Q := fun u6 (pr : (Node × Node) × Option Node) =>
      u6.pc = 0x1dd0#64 ∧ u6.getReg .x2 = spT ∧ u6.getReg .x4 = BitVec.ofNat 64 pos ∧
      u6.getReg .x8 = BitVec.ofNat 64 x15 ∧ u6.getReg .x9 = BitVec.ofNat 64 who15 ∧
      u6.getReg .x18 = s.getReg .x18 ∧ u6.getReg .x19 = BitVec.ofNat 64 who ∧
      u6.getReg .x20 = BitVec.ofNat 64 j ∧
      u6.getReg .x24 = nodeLo0 pr.1.1 ∧ u6.getReg .x25 = nodeLo1 pr.1.1 ∧
      u6.getReg .x26 = BitVec.ofNat 64 (nodeHiBit pr.1.1) ∧
      u6.getReg .x14 = nodeLo0 pr.1.2 ∧ u6.getReg .x15 = nodeLo1 pr.1.2 ∧
      u6.getReg .x16 = BitVec.ofNat 64 (nodeHiBit pr.1.2) ∧
      (if who = who15 ∧ x15 / 2 = j then
         ∃ n1, pr.2 = some n1 ∧ InChain n1 ∧ NarrSlotAt u6 5 n1
       else pr.2 = none) ∧
      RegsPreserved tmPairClob s u6 ∧
      MemEqOutside
        (if who = who15 ∧ x15 / 2 = j then
           [(0x1000, 0x1040), (0x1200, 0x1220), (0x20A0, 0x20C0), (spT.toNat - 48, spT.toNat)]
         else [(0x1000, 0x1040), (0x1200, 0x1220)]) s u6)
    (fun u3 gL ⟨hu3pc, hu3sp, hu3_4, hu3_8, hu3_9, hu3_18, hu3_19, hu3_20, hu3_21,
        hu3_14, hu3_15, hu3_16, hglCh, hsvLCh, hregs03, hsvL, hmem03⟩ => by
      have hrt3 : EbufSlotAt u3 (2 * j + 1) rt := by
        by_cases hL : who = who15 ∧ x15 ^^^ 1 = 2 * j
        · simp only [hL, ↓reduceIte] at hmem03
          exact ebufSlotAt_of_frame hrt hmem03 (fun rng hr => by
            rcases List.mem_cons.mp hr with rfl | h1; right; omega
            rcases List.mem_cons.mp h1 with rfl | h2; right; omega
            rcases List.mem_cons.mp h2 with rfl | h3; left; omega
            simp at h3; subst h3; left; omega) (by omega)
        · simp only [hL, Bool.false_eq_true, ↓reduceIte] at hmem03
          exact ebufSlotAt_of_frame hrt hmem03 (fun rng hr => by
            rcases List.mem_cons.mp hr with rfl | h1; right; omega
            simp at h1; subst h1; right; omega) (by omega)
      have hR := tmJ1Right_spec pos who15 x15 who j cw gL.1 rt hpos hx hwho15 hwho hj hcw0 hcw1 hcw2 hrtCh
        spT hspLo hspHi hspAl u3 hu3pc hu3sp hu3_4 hu3_8 hu3_9 (hu3_18.trans hx18) hu3_19 hu3_20 hu3_21
        hu3_14 hu3_15 hu3_16 hrt3
      refine simRun_map_cost (f := fun gR => ((gL.1, gR.1), gL.2.or gR.2)) hR ?_
      have hx15_xor : x15 ^^^ 1 = if x15 % 2 = 0 then x15 + 1 else x15 - 1 := by
        rcases show x15 = 0 ∨ x15 = 1 ∨ x15 = 2 ∨ x15 = 3 by omega with rfl | rfl | rfl | rfl <;> decide
      exact fun u6 gR ⟨hu6pc, hu6sp, hu6_4, hu6_8, hu6_9, hu6_18, hu6_19, hu6_20,
          hu6_24, hu6_25, hu6_26, hu6_14, hu6_15, hu6_16, hgrCh, hsvRCh, hregs36, hsvR, hmem36⟩ => by
          have hjSub : ∀ r, r ∈ tmJ1InnerClob → r ∈ tmPairClob := by unfold tmJ1InnerClob tmPairClob tmInnerClob; decide
          refine ⟨hu6pc, hu6sp, hu6_4, hu6_8, hu6_9, hu6_18.trans hu3_18, hu6_19, hu6_20,
            hu6_24, hu6_25, hu6_26, hu6_14, hu6_15, hu6_16, ?_,
            hregs03.trans hregs36 hjSub hjSub, ?_⟩
          · by_cases hw : who = who15
            · by_cases hdiv : x15 / 2 = j
              · have hcas : (x15 ^^^ 1 = 2 * j) ∨ (x15 ^^^ 1 = 2 * j + 1) := by
                  split_ifs at hx15_xor <;> omega
                simp only [eq_true (⟨hw, hdiv⟩ : who = who15 ∧ x15 / 2 = j), ↓reduceIte]
                rcases hcas with hL | hR'
                · have hnR : ¬ (who = who15 ∧ x15 ^^^ 1 = 2 * j + 1) := by omega
                  have hL' : who = who15 ∧ x15 ^^^ 1 = 2 * j := ⟨hw, hL⟩
                  simp only [eq_true hL', ↓reduceIte] at hsvL; obtain ⟨n1, hgL2, hns⟩ := hsvL
                  simp only [eq_false hnR, ↓reduceIte] at hsvR hmem36
                  refine ⟨n1, by simp [hgL2, Option.or], hsvLCh n1 hgL2, ?_⟩
                  exact narrSlotAt_of_frame hns hmem36 (fun rng hr => by
                    rcases List.mem_cons.mp hr with rfl | h1; right; decide
                    rcases List.mem_singleton.mp h1 with rfl; right; decide) (by decide)
                · have hR'' : who = who15 ∧ x15 ^^^ 1 = 2 * j + 1 := ⟨hw, hR'⟩
                  have hnL : ¬ (who = who15 ∧ x15 ^^^ 1 = 2 * j) := by omega
                  simp only [eq_false hnL, ↓reduceIte] at hsvL
                  simp only [eq_true hR'', ↓reduceIte] at hsvR
                  obtain ⟨n1, hgR2, hns⟩ := hsvR
                  exact ⟨n1, by simp [hsvL, hgR2, Option.or], hsvRCh n1 hgR2, hns⟩
              · have hnL : ¬ (who = who15 ∧ x15 ^^^ 1 = 2 * j) := by split_ifs at hx15_xor <;> omega
                have hnR : ¬ (who = who15 ∧ x15 ^^^ 1 = 2 * j + 1) := by split_ifs at hx15_xor <;> omega
                simp only [eq_false (by omega : ¬ (who = who15 ∧ x15 / 2 = j)), ↓reduceIte,
                  eq_false hnL, eq_false hnR] at hsvL hsvR ⊢
                simp [hsvL, hsvR, Option.or]
            · simp [hw] at hsvL hsvR ⊢; simp [hsvL, hsvR, Option.or]
          · by_cases hw : who = who15
            · by_cases hdiv : x15 / 2 = j
              · simp only [eq_true (⟨hw, hdiv⟩ : who = who15 ∧ x15 / 2 = j), ↓reduceIte]
                by_cases hL : who = who15 ∧ x15 ^^^ 1 = 2 * j
                · have hnR : ¬ (who = who15 ∧ x15 ^^^ 1 = 2 * j + 1) := by omega
                  simp only [eq_true hL, ↓reduceIte] at hmem03; simp only [eq_false hnR, ↓reduceIte] at hmem36
                  exact fun a ha => (hmem36 a (fun r hr => ha r (by simp at hr; rcases hr with rfl | rfl <;> simp))).trans (hmem03 a ha)
                · have hR'' : who = who15 ∧ x15 ^^^ 1 = 2 * j + 1 := by constructor; exact hw; split_ifs at hx15_xor <;> omega
                  simp only [eq_false hL, ↓reduceIte] at hmem03; simp only [eq_true hR'', ↓reduceIte] at hmem36
                  exact fun a ha => (hmem36 a ha).trans (hmem03 a (fun r hr => ha r (by simp at hr; rcases hr with rfl | rfl <;> simp)))
              · have hnL : ¬ (who = who15 ∧ x15 ^^^ 1 = 2 * j) := by split_ifs at hx15_xor <;> omega
                have hnR : ¬ (who = who15 ∧ x15 ^^^ 1 = 2 * j + 1) := by split_ifs at hx15_xor <;> omega
                simp only [eq_false (by omega : ¬ (who = who15 ∧ x15 / 2 = j)), ↓reduceIte,
                  eq_false hnL, eq_false hnR] at hmem03 hmem36 ⊢
                exact fun a ha => (hmem36 a ha).trans (hmem03 a ha)
            · simp only [hw, false_and, ↓reduceIte] at hmem03 hmem36 ⊢
              exact fun a ha => (hmem36 a ha).trans (hmem03 a ha))
  have hres := simRun_bind_cost h2 (m₂ := 63) (y₂ := 65 + ORACLE_QUERY_RISCV_CYCLES) (b₂ := 1) (k₂ := 1)
    (Q := fun t (res : Node × Option Node) =>
      t.pc = (if j + 1 < 2 then 0x1cf4#64 else 0x1e40#64) ∧
      t.getReg .x2 = spT ∧ t.getReg .x4 = BitVec.ofNat 64 pos ∧
      t.getReg .x8 = BitVec.ofNat 64 x15 ∧ t.getReg .x9 = BitVec.ofNat 64 who15 ∧
      t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = BitVec.ofNat 64 who ∧
      t.getReg .x20 = BitVec.ofNat 64 (j + 1) ∧
      RegsPreserved tmPairClob s t ∧ InChain res.1 ∧ EbufSlotAt t (4 + j) res.1 ∧
      (if who = who15 ∧ x15 / 2 = j then
         ∃ n1, res.2 = some n1 ∧ InChain n1 ∧ NarrSlotAt t 5 n1
       else res.2 = none) ∧
      MemEqOutside
        (if who = who15 ∧ x15 / 2 = j then
           [(0x1000, 0x1040), (0x1200, 0x1220),
            (0x1400 + 32 * (4 + j), 0x1400 + 32 * (4 + j) + 32),
            (0x20A0, 0x20C0), (spT.toNat - 48, spT.toNat)]
         else
           [(0x1000, 0x1040), (0x1200, 0x1220),
            (0x1400 + 32 * (4 + j), 0x1400 + 32 * (4 + j) + 32)]) s t)
    fun u6 pr ⟨hu6pc, hu6sp, hu6_4, hu6_8, hu6_9, hu6_18, hu6_19, hu6_20,
        hu6_24, hu6_25, hu6_26, hu6_14, hu6_15, hu6_16, hsv6, hregs06, hmem06⟩ => by
      have hsubP : CodeAt signImage 0x1dd0#64 tmBlkJ1PairPre := tm_code_sub (lo := 149) (len := 13) (by decide)
      have hstP : Steps signImage u6 13 13 (tmSymJ1PairPre.res.st.toState u6 (tmSymJ1PairPre.res.pc.eval u6)) :=
        Steps.of_eq (symRun_sound tmSymJ1PairPre hsubP u6 hu6pc trivial) rfl rfl
      set u7 := tmSymJ1PairPre.res.st.toState u6 (tmSymJ1PairPre.res.pc.eval u6) with hu7
      have hu7pc : u7.pc = 0x1e04#64 := by simp only [hu7, SymState.toState_pc, tmSymJ1PairPre.res, E.eval]
      have hregs67 : RegsPreserved tmInnerClob u6 u7 := SymState.regsPreserved tmPresJ1PairPre u6 _
      have hmem67 : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil tmNilJ1PairPre u6 _
      have hw0node : u7.getReg .x10 = BitVec.ofNat 64 (w0FtsNode S_TERM 1 who j) := by
        simp only [hu7, SymState.toState_getReg, tmSymJ1PairPre.res, RegFile.get, E.eval, BinOp.eval, hu6_19, hu6_20]
        have hpre : (0x3004#64 : Word) =
            ((BitVec.ofNat 64 TAG_FTS_NODE) ||| (BitVec.ofNat 64 S_TERM <<< 8)) ||| (BitVec.ofNat 64 1 <<< 13) := rfl
        rw [hpre]
        exact w0FtsNode_bv S_TERM 1 who j (by unfold S_TERM; decide) (by decide) hwho (by omega)
      have hw0lt : w0FtsNode S_TERM 1 who j < 2 ^ 40 := by unfold w0FtsNode TAG_FTS_NODE S_TERM; omega
      have hsubHA : CodeAt signImage 0x1e08#64 tmBlkJ1HoutArgs := tm_code_sub (lo := 163) (len := 2) (by decide)
      have htail := tmMergeTail_spec 162 (by decide) 0xe74ff0ef#32 0x1ff674#21 (by decide) rfl (by decide)
        0xd70ff0ef#32 0x1ff570#21 (by decide) rfl (by decide)
        (fun x hx => by
          have hstA := Steps.of_eq (symRun_sound tmSymJ1HoutArgs hsubHA x hx trivial) rfl rfl
          refine ⟨_, hstA, by simp [SymState.toState_pc, tmSymJ1HoutArgs.res, E.eval],
            by simp [SymState.toState_getReg, tmSymJ1HoutArgs.res, RegFile.get, E.eval],
            by simp [SymState.toState_getReg, tmSymJ1HoutArgs.res, RegFile.get, E.eval],
            SymState.regsPreserved tmPresJ1HoutArgs x _, SymState.memEq_of_nil tmNilJ1HoutArgs x _⟩)
        (w0FtsNode S_TERM 1 who j) pos hw0lt pr.1.1 pr.1.2 u7 hu7pc hw0node
        (by simp only [hu7, SymState.toState_getReg, tmSymJ1PairPre.res, RegFile.get, E.eval, hu6_4])
        (by simp only [hu7, SymState.toState_getReg, tmSymJ1PairPre.res, RegFile.get, E.eval, hu6_24])
        (by simp only [hu7, SymState.toState_getReg, tmSymJ1PairPre.res, RegFile.get, E.eval, hu6_25])
        (by simp only [hu7, SymState.toState_getReg, tmSymJ1PairPre.res, RegFile.get, E.eval, hu6_26])
        (by simp only [hu7, SymState.toState_getReg, tmSymJ1PairPre.res, RegFile.get, E.eval, hu6_14])
        (by simp only [hu7, SymState.toState_getReg, tmSymJ1PairPre.res, RegFile.get, E.eval, hu6_15])
        (by simp only [hu7, SymState.toState_getReg, tmSymJ1PairPre.res, RegFile.get, E.eval, hu6_16])
      rw [pairQuery_eq_wireFtsNode] at htail
      have hmt : SimRun signImage u6 (HashSpec.query (wireFtsNode pos S_TERM 1 who j pr.1.1 pr.1.2)) 52
          (fun u8 ans c =>
            (u8.pc = 0x1e14#64 ∧
             u8.getReg .x14 = nodeLo0 (chainNodeOf ans) ∧
             u8.getReg .x15 = nodeLo1 (chainNodeOf ans) ∧
             u8.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (chainNodeOf ans)) ∧
             RegsPreserved tmInnerClob u6 u8 ∧
             MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] u6 u8) ∧
            c.steps ≤ 52 ∧ c.cycles ≤ 54 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1) :=
        simRun_steps_then_cost hstP (htail.conseq (le_refl _) fun u8 ans c ⟨hpc8, r14, r15, r16, hr78, hm78, hst, hcyc, hblk, hcal⟩ _ =>
          ⟨⟨hpc8, r14, r15, r16, hregs67.trans hr78 (fun _ h => h) (fun _ h => h),
            fun a ha => (hm78 a ha).trans (hmem67 a)⟩, hst, hcyc, hblk, hcal⟩)
      exact (simRun_bind_cost hmt (m₂ := 11) (y₂ := 11) (b₂ := 0) (k₂ := 0)
        fun u8 ans ⟨hu8pc, hu8_14, hu8_15, hu8_16, hregs68, hmem68⟩ => by
        have hinSub : ∀ r, r ∈ tmInnerClob → r ∈ tmPairClob := by unfold tmInnerClob tmPairClob tmJ1InnerClob; decide
        have hu8_20 : u8.getReg .x20 = BitVec.ofNat 64 j := (hregs68 .x20 (by unfold tmInnerClob; decide)).trans hu6_20
        have hsubSL : CodeAt signImage 0x1e14#64 tmBlkJ1StoreLoop := tm_code_sub (lo := 166) (len := 11) (by decide)
        have hvalEbuf : ∀ off, off ≤ 16 → off % 8 = 0 →
            accessValid (ebufAddr (4 + j) + BitVec.ofNat 64 off) 8 = true := by
          intro off hoff hal; refine accessValid_of_nat _ 8 ?_ ?_
          · rw [ebufAddr_add_toNat (4 + j) off (by omega) (by omega)]; unfold MEMORY_BYTES; omega
          · rw [ebufAddr_add_toNat (4 + j) off (by omega) (by omega)]; omega
        have hoblSL : tmSymJ1StoreLoop.res.obligs u8 := by
          have hv0 : accessValid (ebufAddr (4 + j) + BitVec.ofNat 64 0) 8 = true := hvalEbuf 0 (by decide) (by decide)
          have hv8 : accessValid (ebufAddr (4 + j) + BitVec.ofNat 64 8) 8 = true := hvalEbuf 8 (by decide) (by decide)
          have hv16 : accessValid (ebufAddr (4 + j) + BitVec.ofNat 64 16) 8 = true := hvalEbuf 16 (by decide) (by decide)
          simp only [Result.obligs, tmSymJ1StoreLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hu8_20, show (5#64 : Word).toNat % 64 = 5 from rfl,
            bv_jplus4_ebuf_off j 0 hj (by decide), bv_jplus4_ebuf_off j 8 hj (by decide), bv_jplus4_ebuf_off j 16 hj (by decide)]
          simp only [hv0, hv8, hv16, true_and, and_true]
        have hstSL : Steps signImage u8 11 11 (tmSymJ1StoreLoop.res.st.toState u8 (tmSymJ1StoreLoop.res.pc.eval u8)) :=
          Steps.of_eq (symRun_sound tmSymJ1StoreLoop hsubSL u8 hu8pc hoblSL) rfl rfl
        refine simRun_of_steps_val_post (chainNodeOf ans, pr.2) hstSL ?_
        have hregsSL : RegsPreserved tmLeafClob u8 (tmSymJ1StoreLoop.res.st.toState u8 (tmSymJ1StoreLoop.res.pc.eval u8)) :=
          SymState.regsPreserved tmPresJ1StoreLoop u8 _
        have hlSub : ∀ r, r ∈ tmLeafClob → r ∈ tmPairClob := by unfold tmLeafClob tmPairClob tmJ1InnerClob tmInnerClob; decide
        have hregs0SL : RegsPreserved tmPairClob s (tmSymJ1StoreLoop.res.st.toState u8 (tmSymJ1StoreLoop.res.pc.eval u8)) :=
          hregs06.trans (hregs68.trans hregsSL hinSub hlSub) (fun _ h => h) (fun _ h => h)
        have hinc : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
        have hne_ebuf : ∀ a b : Nat, a ≤ 16 → b ≤ 16 → a ≠ b →
            ebufAddr (4 + j) + BitVec.ofNat 64 a ≠ ebufAddr (4 + j) + BitVec.ofNat 64 b := fun a b ha hb hab heq => by
          have h := congrArg BitVec.toNat heq
          rw [ebufAddr_add_toNat (4 + j) a (by omega) (by omega), ebufAddr_add_toNat (4 + j) b (by omega) (by omega)] at h; omega
        have hmemSL : MemEqOutside [(0x1400 + 32 * (4 + j), 0x1400 + 32 * (4 + j) + 32)] u8
            (tmSymJ1StoreLoop.res.st.toState u8 (tmSymJ1StoreLoop.res.pc.eval u8)) :=
          SymState.memEqOutside u8 _ (by
            intro kv hkv addr had
            have hdisj : addr.toNat < 5120 + 32 * (4 + j) ∨ 5120 + 32 * (4 + j) + 32 ≤ addr.toNat :=
              had (0x1400 + 32 * (4 + j), 0x1400 + 32 * (4 + j) + 32) List.mem_cons_self
            simp only [tmSymJ1StoreLoop.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
            rcases hkv with rfl | rfl | rfl <;>
              (simp only [Addr.eval, E.eval, BinOp.eval, hu8_20, show (5#64 : Word).toNat % 64 = 5 from rfl,
                bv_jplus4_ebuf_off j 0 hj (by decide), bv_jplus4_ebuf_off j 8 hj (by decide), bv_jplus4_ebuf_off j 16 hj (by decide)];
               intro heq; have h := congrArg BitVec.toNat heq
               (first
               | rw [ebufAddr_add_toNat (4 + j) 0 (by omega) (by decide)] at h
               | rw [ebufAddr_add_toNat (4 + j) 8 (by omega) (by decide)] at h
               | rw [ebufAddr_add_toNat (4 + j) 16 (by omega) (by decide)] at h)
               omega))
        refine ⟨?_, (hregs0SL .x2 (by unfold tmPairClob tmJ1InnerClob tmInnerClob; decide)).trans hsp,
          (hregs0SL .x4 (by unfold tmPairClob tmJ1InnerClob tmInnerClob; decide)).trans hx4,
          (hregs0SL .x8 (by unfold tmPairClob tmJ1InnerClob tmInnerClob; decide)).trans hx8,
          (hregs0SL .x9 (by unfold tmPairClob tmJ1InnerClob tmInnerClob; decide)).trans hx9,
          hregs0SL .x18 (by unfold tmPairClob tmJ1InnerClob tmInnerClob; decide),
          (hregs0SL .x19 (by unfold tmPairClob tmJ1InnerClob tmInnerClob; decide)).trans hx19,
          ?_, hregs0SL, inChain_chainNodeOf ans, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
        · simp only [SymState.toState_pc, tmSymJ1StoreLoop.res, E.eval, CmpOp.eval, BinOp.eval, hu8_20, hinc,
            bv_ult_nat_iff (by omega : j + 1 < 2 ^ 64) (by decide : 2 < 2 ^ 64)]
          by_cases hlt : j + 1 < 2 <;> simp [hlt]
        · simp only [SymState.toState_getReg, tmSymJ1StoreLoop.res, RegFile.get, E.eval, BinOp.eval, hu8_20, hinc]
        · rw [← BitVec.add_zero (ebufAddr (4 + j))]
          simp only [SymState.toState_getMem, tmSymJ1StoreLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
            hu8_20, show (5#64 : Word).toNat % 64 = 5 from rfl,
            bv_jplus4_ebuf_off j 0 hj (by decide), bv_jplus4_ebuf_off j 8 hj (by decide), bv_jplus4_ebuf_off j 16 hj (by decide), hu8_14]
          repeat' first | rw [ite_true] | rw [if_neg (hne_ebuf _ _ (by decide) (by decide) (by decide))]
          try rfl
        · simp only [SymState.toState_getMem, tmSymJ1StoreLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
            hu8_20, show (5#64 : Word).toNat % 64 = 5 from rfl,
            bv_jplus4_ebuf_off j 0 hj (by decide), bv_jplus4_ebuf_off j 8 hj (by decide), bv_jplus4_ebuf_off j 16 hj (by decide), hu8_15]
          repeat' first | rw [ite_true] | rw [if_neg (hne_ebuf _ _ (by decide) (by decide) (by decide))]
          try rfl
        · simp only [SymState.toState_getMem, tmSymJ1StoreLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
            hu8_20, show (5#64 : Word).toNat % 64 = 5 from rfl,
            bv_jplus4_ebuf_off j 0 hj (by decide), bv_jplus4_ebuf_off j 8 hj (by decide), bv_jplus4_ebuf_off j 16 hj (by decide), hu8_16]
          repeat' first | rw [ite_true] | rw [if_neg (hne_ebuf _ _ (by decide) (by decide) (by decide))]
          try rfl
        · by_cases h : who = who15 ∧ x15 / 2 = j
          · simp only [eq_true h, ↓reduceIte] at hsv6 ⊢
            obtain ⟨n1, hpr2, hnCh, hns⟩ := hsv6
            refine ⟨n1, hpr2, hnCh, ?_⟩
            exact narrSlotAt_of_frame (narrSlotAt_of_frame hns hmem68 (fun rng hr => by
              rcases List.mem_cons.mp hr with rfl | h1; right; decide; rcases List.mem_singleton.mp h1 with rfl; right; decide) (by decide))
              hmemSL (fun rng hr => by rcases List.mem_singleton.mp hr with rfl; right; omega) (by decide)
          · simp only [eq_false h, ↓reduceIte] at hsv6 ⊢; exact hsv6
        · by_cases h : who = who15 ∧ x15 / 2 = j
          · simp only [eq_true h, ↓reduceIte] at hmem06 ⊢
            intro a ha
            rw [hmemSL a (fun r hr => by rcases List.mem_singleton.mp hr with rfl; exact ha _ (by simp)),
                hmem68 a (fun r hr => by rcases List.mem_cons.mp hr with rfl | h1; exact ha _ (by simp); rcases List.mem_singleton.mp h1 with rfl; exact ha _ (by simp)),
                hmem06 a (fun r hr => by
                  rcases List.mem_cons.mp hr with rfl | h1; exact ha _ (by simp)
                  rcases List.mem_cons.mp h1 with rfl | h2; exact ha _ (by simp)
                  rcases List.mem_cons.mp h2 with rfl | h3; exact ha _ (by simp)
                  rcases List.mem_singleton.mp h3 with rfl; exact ha _ (by simp))]
          · simp only [eq_false h, ↓reduceIte] at hmem06 ⊢
            intro a ha
            rw [hmemSL a (fun r hr => by rcases List.mem_singleton.mp hr with rfl; exact ha _ (by simp)),
                hmem68 a (fun r hr => by rcases List.mem_cons.mp hr with rfl | h1; exact ha _ (by simp); rcases List.mem_singleton.mp h1 with rfl; exact ha _ (by simp)),
                hmem06 a (fun r hr => by rcases List.mem_cons.mp hr with rfl | h1; exact ha _ (by simp); rcases List.mem_singleton.mp h1 with rfl; exact ha _ (by simp))]).conseq
        (by decide) fun t res c ⟨hp, hst, hcyc, hblk, hcal⟩ _ => ⟨hp, by omega, by omega, hblk, hcal⟩
  have hcomp :
      (do
        let pr ← (do
          let gL ← ftsGuardWithSave pos S_TERM 1 who (2 * j) CAPS_TERM_1 false
            (if who = who15 ∧ x15 ^^^ 1 = 2 * j then some (cw 1) else none) lt
          let a ← ftsGuardWithSave pos S_TERM 1 who (2 * j + 1) CAPS_TERM_1 false
            (if who = who15 ∧ x15 ^^^ 1 = 2 * j + 1 then some (cw 1) else none) rt
          pure ((gL.1, a.1), gL.2.or a.2))
        let ans ← HashSpec.query (wireFtsNode pos S_TERM 1 who j pr.1.1 pr.1.2)
        pure (chainNodeOf ans, pr.2)) =
      ftsMergePairM pos S_TERM 1 who j CAPS_TERM_1 false
        (if who = who15 then some (x15 ^^^ 1, cw 1) else none) lt rt := by
    by_cases hw : who = who15 <;> simp [ftsMergePairM, hw, eq_comm, bind_assoc, pure_bind]
  rw [hcomp] at hres
  refine hres.conseq (le_refl _) ?_
  rintro t res c ⟨hp, hst, hcyc, hblk, hcal⟩ _
  exact ⟨hp, by omega, by omega, by omega, by omega⟩

private theorem tmJ0Left_spec
    (pos who15 x15 who : Nat) (cw : Cw3) (e4 : Node)
    (hpos : pos < 2 ^ 37) (hx : x15 < 4) (hwho15 : who15 < 512) (hwho : who < 512)
    (hcw0 : cw 0 ≤ 7) (hcw1 : cw 1 ≤ 7) (hcw2 : cw 2 ≤ 11) (he4Ch : InChain e4)
    (spT : Word) (hspLo : 0x10000 + 48 ≤ spT.toNat) (hspHi : spT.toNat ≤ RODATA_LO) (hspAl : spT.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = 0x1e40#64) (hsp : s.getReg .x2 = spT)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 pos) (hx8 : s.getReg .x8 = BitVec.ofNat 64 x15)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 who15) (hx18 : s.getReg .x18 = (packCw3 cw).zeroExtend 64)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 who)
    (he4 : EbufSlotAt s 4 e4) :
    SimRun signImage s
      (ftsGuardWithSave pos S_TERM 0 who 0 CAPS_TERM_0 false
        (if who = who15 ∧ (x15 / 2) ^^^ 1 = 0 then some (cw 0) else none) e4) 276
      (fun u3 gr c =>
        (u3.pc = 0x1e90#64 ∧
         u3.getReg .x2 = spT ∧
         u3.getReg .x4 = BitVec.ofNat 64 pos ∧
         u3.getReg .x8 = BitVec.ofNat 64 x15 ∧
         u3.getReg .x9 = BitVec.ofNat 64 who15 ∧
         u3.getReg .x18 = s.getReg .x18 ∧
         u3.getReg .x19 = BitVec.ofNat 64 who ∧
         u3.getReg .x14 = nodeLo0 gr.1 ∧
         u3.getReg .x15 = nodeLo1 gr.1 ∧
         u3.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gr.1) ∧
         InChain gr.1 ∧
         (∀ m, gr.2 = some m → InChain m) ∧
         RegsPreserved tmInnerClob s u3 ∧
         (if who = who15 ∧ (x15 / 2) ^^^ 1 = 0 then ∃ mid, gr.2 = some mid ∧ NarrSlotAt u3 6 mid else gr.2 = none) ∧
         MemEqOutside
           (if who = who15 ∧ (x15 / 2) ^^^ 1 = 0 then
              [(0x1000, 0x1040), (0x1200, 0x1220), (0x20C0, 0x20E0), (spT.toNat - 48, spT.toNat)]
            else [(0x1000, 0x1040), (0x1200, 0x1220)]) s u3) ∧
        c.steps ≤ 276 ∧ c.cycles ≤ 290 + 7 * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 7 ∧ c.calls = 7) := by
  have hpk := packCw3_zeroExtend cw (by omega) (by omega) (by omega)
  have hcw0ext := cw3_byte_extract cw (by omega) (by omega) (by omega) 0 (by decide)
  have hsub0 : CodeAt signImage 0x1e40#64 tmBlkJ0LeftPre := tm_code_sub (lo := 177) (len := 19) (by decide)
  have hobl0 : tmSymJ0LeftPre.res.obligs s := by
    simp only [Result.obligs, tmSymJ0LeftPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      accessValid, rangeValid, MEMORY_BYTES] <;> decide
  have hst0 : Steps signImage s 19 19 (tmSymJ0LeftPre.res.st.toState s (tmSymJ0LeftPre.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound tmSymJ0LeftPre hsub0 s hpc hobl0) rfl rfl
  set u1 := tmSymJ0LeftPre.res.st.toState s (tmSymJ0LeftPre.res.pc.eval s) with hu1
  have hu1pc : u1.pc = 0x1e8c#64 := by simp only [hu1, SymState.toState_pc, tmSymJ0LeftPre.res, E.eval]
  have hregs01 : RegsPreserved tmInnerClob s u1 := SymState.regsPreserved tmPresJ0LeftPre s _
  have hmem01 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil tmNilJ0LeftPre s _
  have he4a : s.getMem 5248#64 = nodeLo0 e4 := he4.1
  have he4b : s.getMem 5256#64 = nodeLo1 e4 := he4.2.1
  have he4c : s.getMem 5264#64 = BitVec.ofNat 64 (nodeHiBit e4) := he4.2.2
  have hu1_14 : u1.getReg .x14 = nodeLo0 e4 := by simp only [hu1, SymState.toState_getReg, tmSymJ0LeftPre.res, RegFile.get, E.eval, he4a]
  have hu1_15 : u1.getReg .x15 = nodeLo1 e4 := by simp only [hu1, SymState.toState_getReg, tmSymJ0LeftPre.res, RegFile.get, E.eval, he4b]
  have hu1_16 : u1.getReg .x16 = BitVec.ofNat 64 (nodeHiBit e4) := by simp only [hu1, SymState.toState_getReg, tmSymJ0LeftPre.res, RegFile.get, E.eval, he4c]
  have hxdiv : (x15 / 2) ^^^ 1 < 4 := by
    rcases show x15 = 0 ∨ x15 = 1 ∨ x15 = 2 ∨ x15 = 3 by omega with rfl | rfl | rfl | rfl <;> decide
  have hu1_13 : u1.getReg .x13 = BitVec.ofNat 64 (if decide (who = who15 ∧ (x15 / 2) ^^^ 1 = 0) then 1 else 0) := by
    simp only [hu1, SymState.toState_getReg, tmSymJ0LeftPre.res, RegFile.get, E.eval, BinOp.eval,
      hx8, hx19, hx9, show (1#64 : Word).toNat % 64 = 1 from rfl,
      bv_shr_ofNat (by omega : x15 < 2 ^ 64), show (2 : Nat) ^ 1 = 2 from rfl,
      bv_xor_one_ofNat (by omega : x15 / 2 < 2 ^ 64)]
    rw [← @BitVec.xor_zero 64 (BitVec.ofNat 64 ((x15 / 2) ^^^ 1)),
      show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, BitVec.or_comm]
    simpa using bv_ult_or_one_eq (by omega : who < 2 ^ 64) (by omega : who15 < 2 ^ 64)
      (by omega : (x15 / 2) ^^^ 1 < 2 ^ 64) (by decide : 0 < 2 ^ 64)
  have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 (cw 0) := by
    simp only [hu1, SymState.toState_getReg, tmSymJ0LeftPre.res, RegFile.get, E.eval, BinOp.eval, hx18, hpk]
    simpa [show (⟨0, (by decide : 0 < 3)⟩ : Fin 3) = 0 from rfl] using hcw0ext
  have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (w0FtsGuard S_TERM 0 who 0) := by
    simp only [hu1, SymState.toState_getReg, tmSymJ0LeftPre.res, RegFile.get, E.eval, BinOp.eval, hx19,
      show (16#64 : Word).toNat % 64 = 16 from rfl]
    have hpre : (0x1003#64 : Word) =
        ((BitVec.ofNat 64 TAG_FTS_GUARD) ||| (BitVec.ofNat 64 S_TERM <<< 8)) ||| (BitVec.ofNat 64 0 <<< 13) := rfl
    have hz : ∀ x : Word, x ||| (BitVec.ofNat 64 0 <<< 26) = x := fun x => by simp
    rw [hpre, ← hz (_ ||| (BitVec.ofNat 64 who <<< 16))]
    exact w0FtsGuard_bv S_TERM 0 who 0 (by unfold S_TERM; decide) (by decide) hwho (by decide)
  have hjal1 := tm_jal_ra_at (lo := 196) (w := 0xc0dff0ef#32) (off := 0x1ffc0c#21) (by decide)
    (by decide) rfl u1 hu1pc
  set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1ffc0c#21) with hu2
  have hu2pc : u2.pc = SG_PC_fts_guard_opt := by
    change u1.pc + signExtend21 0x1ffc0c#21 = SG_PC_fts_guard_opt; rw [hu1pc, SG_PC_fts_guard_opt]; decide
  have hu2_reg : ∀ r, r ≠ .x1 → u2.getReg r = u1.getReg r := fun r hr => by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hmem02 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem01]
  have hfgo := ftsGuardOpt_wire_spec S_TERM 0 who 0 pos CAPS_TERM_0 (cw 0) 6 false
    (decide (who = who15 ∧ (x15 / 2) ^^^ 1 = 0)) e4 (by unfold S_TERM; decide) (by decide) hwho (by decide)
    (by unfold CAPS_TERM_0; decide) hcw0 (by decide) spT (by omega) hspHi hspAl u2 hu2pc
    (by rw [hu2_reg .x2 (by decide)]; exact (hregs01 .x2 (by unfold tmInnerClob; decide)).trans hsp)
    (by rw [hu2_reg .x10 (by decide), hu1_10])
    (by rw [hu2_reg .x11 (by decide)]; simp only [hu1, SymState.toState_getReg, tmSymJ0LeftPre.res, RegFile.get, E.eval, hx4])
    (by rw [hu2_reg .x12 (by decide)]; simp only [hu1, SymState.toState_getReg, tmSymJ0LeftPre.res, RegFile.get, E.eval]; unfold CAPS_TERM_0; rfl)
    (by rw [hu2_reg .x13 (by decide), hu1_13]) (by rw [hu2_reg .x14 (by decide), hu1_14])
    (by rw [hu2_reg .x15 (by decide), hu1_15]) (by rw [hu2_reg .x16 (by decide), hu1_16])
    (by rw [hu2_reg .x17 (by decide)]; simp only [hu1, SymState.toState_getReg, tmSymJ0LeftPre.res, RegFile.get, E.eval]; rfl)
    (by rw [hu2_reg .x5 (by decide), hu1_5])
    (by rw [hu2_reg .x6 (by decide)]; simp only [hu1, SymState.toState_getReg, tmSymJ0LeftPre.res, RegFile.get, E.eval])
  have heqS : (if (decide (who = who15 ∧ (x15 / 2) ^^^ 1 = 0)) = true then some (cw 0) else none) =
      (if who = who15 ∧ (x15 / 2) ^^^ 1 = 0 then some (cw 0) else none) := by
    by_cases h : who = who15 ∧ (x15 / 2) ^^^ 1 = 0 <;> simp [h]
  rw [← heqS]
  refine (SimRun.steps_then (hst0.trans hjal1) hfgo).conseq (by unfold CAPS_TERM_0; decide) ?_
  rintro u3 gr c ⟨c', ⟨hu3pc, hu3_14, hu3_15, hu3_16, _, hCh, hregsF, hmemF, hst', hcyc', hblk', hcal'⟩, _, rfl⟩ _
  have hfgoSub : ∀ r, r ∈ ftsGuardOptClob → r ∈ tmInnerClob := by unfold ftsGuardOptClob tmInnerClob; decide
  have hu2p : RegsPreserved [.x1] u1 u2 := fun r hr => hu2_reg r (by intro h; subst h; simp at hr)
  have hregs03 : RegsPreserved tmInnerClob s u3 :=
    hregs01.trans (hu2p.trans hregsF (by unfold tmInnerClob; decide) hfgoSub) (fun _ h => h) (fun _ h => h)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hu3_14, hu3_15, hu3_16, (hCh rfl he4Ch).1, (hCh rfl he4Ch).2,
    hregs03, ?_, ?_⟩,
    by change 19 + 1 + c'.steps ≤ _; unfold CAPS_TERM_0 at hst'; omega,
    by change 19 + 1 + c'.cycles ≤ _; unfold CAPS_TERM_0 at hcyc'; omega,
    by simp [ExecCost.add, hblk', CAPS_TERM_0],
    by simp [ExecCost.add, hcal', CAPS_TERM_0]⟩
  · rw [hu3pc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc]; decide
  · exact (hregs03 .x2 (by unfold tmInnerClob; decide)).trans hsp
  · exact (hregs03 .x4 (by unfold tmInnerClob; decide)).trans hx4
  · exact (hregs03 .x8 (by unfold tmInnerClob; decide)).trans hx8
  · exact (hregs03 .x9 (by unfold tmInnerClob; decide)).trans hx9
  · exact hregs03 .x18 (by unfold tmInnerClob; decide)
  · exact (hregs03 .x19 (by unfold tmInnerClob; decide)).trans hx19
  · by_cases h : who = who15 ∧ (x15 / 2) ^^^ 1 = 0 <;> simp [h] at hmemF ⊢; exact hmemF.1; exact hmemF.1
  · by_cases h : who = who15 ∧ (x15 / 2) ^^^ 1 = 0 <;> simp [h] at hmemF ⊢
    · exact fun a ha => (hmemF.2 a ha).trans (hmem02 a)
    · exact fun a ha => (hmemF.2 a ha).trans (hmem02 a)

private theorem tmJ0Right_spec
    (pos who15 x15 who : Nat) (cw : Cw3) (gL e5 : Node)
    (hpos : pos < 2 ^ 37) (hx : x15 < 4) (hwho15 : who15 < 512) (hwho : who < 512)
    (hcw0 : cw 0 ≤ 7) (hcw1 : cw 1 ≤ 7) (hcw2 : cw 2 ≤ 11) (he5Ch : InChain e5)
    (spT : Word) (hspLo : 0x10000 + 48 ≤ spT.toNat) (hspHi : spT.toNat ≤ RODATA_LO) (hspAl : spT.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = 0x1e90#64) (hsp : s.getReg .x2 = spT)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 pos) (hx8 : s.getReg .x8 = BitVec.ofNat 64 x15)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 who15) (hx18 : s.getReg .x18 = (packCw3 cw).zeroExtend 64)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 who)
    (hg0 : s.getReg .x14 = nodeLo0 gL) (hg1 : s.getReg .x15 = nodeLo1 gL)
    (hg2 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gL))
    (he5 : EbufSlotAt s 5 e5) :
    SimRun signImage s
      (ftsGuardWithSave pos S_TERM 0 who 1 CAPS_TERM_0 false
        (if who = who15 ∧ (x15 / 2) ^^^ 1 = 1 then some (cw 0) else none) e5) 280
      (fun u6 gr c =>
        (u6.pc = 0x1ef0#64 ∧
         u6.getReg .x2 = spT ∧
         u6.getReg .x4 = BitVec.ofNat 64 pos ∧
         u6.getReg .x8 = BitVec.ofNat 64 x15 ∧
         u6.getReg .x9 = BitVec.ofNat 64 who15 ∧
         u6.getReg .x18 = s.getReg .x18 ∧
         u6.getReg .x19 = BitVec.ofNat 64 who ∧
         u6.getReg .x24 = nodeLo0 gL ∧
         u6.getReg .x25 = nodeLo1 gL ∧
         u6.getReg .x26 = BitVec.ofNat 64 (nodeHiBit gL) ∧
         u6.getReg .x14 = nodeLo0 gr.1 ∧
         u6.getReg .x15 = nodeLo1 gr.1 ∧
         u6.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gr.1) ∧
         InChain gr.1 ∧
         (∀ m, gr.2 = some m → InChain m) ∧
         RegsPreserved tmJ1InnerClob s u6 ∧
         (if who = who15 ∧ (x15 / 2) ^^^ 1 = 1 then ∃ mid, gr.2 = some mid ∧ NarrSlotAt u6 6 mid else gr.2 = none) ∧
         MemEqOutside
           (if who = who15 ∧ (x15 / 2) ^^^ 1 = 1 then
              [(0x1000, 0x1040), (0x1200, 0x1220), (0x20C0, 0x20E0), (spT.toNat - 48, spT.toNat)]
            else [(0x1000, 0x1040), (0x1200, 0x1220)]) s u6) ∧
        c.steps ≤ 280 ∧ c.cycles ≤ 294 + 7 * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 7 ∧ c.calls = 7) := by
  have hpk := packCw3_zeroExtend cw (by omega) (by omega) (by omega)
  have hcw0ext := cw3_byte_extract cw (by omega) (by omega) (by omega) 0 (by decide)
  have hsub0 : CodeAt signImage 0x1e90#64 tmBlkJ0RightPre := tm_code_sub (lo := 197) (len := 23) (by decide)
  have hobl0 : tmSymJ0RightPre.res.obligs s := by
    simp only [Result.obligs, tmSymJ0RightPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      accessValid, rangeValid, MEMORY_BYTES] <;> decide
  have hst0 : Steps signImage s 23 23 (tmSymJ0RightPre.res.st.toState s (tmSymJ0RightPre.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound tmSymJ0RightPre hsub0 s hpc hobl0) rfl rfl
  set u4 := tmSymJ0RightPre.res.st.toState s (tmSymJ0RightPre.res.pc.eval s) with hu4
  have hu4pc : u4.pc = 0x1eec#64 := by simp only [hu4, SymState.toState_pc, tmSymJ0RightPre.res, E.eval]
  have hregs04 : RegsPreserved tmJ1InnerClob s u4 := SymState.regsPreserved tmPresJ0RightPre s _
  have hmem04 : ∀ a, u4.getMem a = s.getMem a := SymState.memEq_of_nil tmNilJ0RightPre s _
  have he5a : s.getMem 5280#64 = nodeLo0 e5 := he5.1
  have he5b : s.getMem 5288#64 = nodeLo1 e5 := he5.2.1
  have he5c : s.getMem 5296#64 = BitVec.ofNat 64 (nodeHiBit e5) := he5.2.2
  have hu4_24 : u4.getReg .x24 = nodeLo0 gL := by simp only [hu4, SymState.toState_getReg, tmSymJ0RightPre.res, RegFile.get, E.eval, hg0]
  have hu4_25 : u4.getReg .x25 = nodeLo1 gL := by simp only [hu4, SymState.toState_getReg, tmSymJ0RightPre.res, RegFile.get, E.eval, hg1]
  have hu4_26 : u4.getReg .x26 = BitVec.ofNat 64 (nodeHiBit gL) := by simp only [hu4, SymState.toState_getReg, tmSymJ0RightPre.res, RegFile.get, E.eval, hg2]
  have hu4_14 : u4.getReg .x14 = nodeLo0 e5 := by simp only [hu4, SymState.toState_getReg, tmSymJ0RightPre.res, RegFile.get, E.eval, he5a]
  have hu4_15 : u4.getReg .x15 = nodeLo1 e5 := by simp only [hu4, SymState.toState_getReg, tmSymJ0RightPre.res, RegFile.get, E.eval, he5b]
  have hu4_16 : u4.getReg .x16 = BitVec.ofNat 64 (nodeHiBit e5) := by simp only [hu4, SymState.toState_getReg, tmSymJ0RightPre.res, RegFile.get, E.eval, he5c]
  have hxdiv : (x15 / 2) ^^^ 1 < 2 := by
    rcases show x15 = 0 ∨ x15 = 1 ∨ x15 = 2 ∨ x15 = 3 by omega with rfl | rfl | rfl | rfl <;> decide
  have hxdiv2 : ((x15 / 2) ^^^ 1) ^^^ 1 < 2 := xor1_lt2 hxdiv
  have hu4_13 : u4.getReg .x13 = BitVec.ofNat 64 (if decide (who = who15 ∧ (x15 / 2) ^^^ 1 = 1) then 1 else 0) := by
    simp only [hu4, SymState.toState_getReg, tmSymJ0RightPre.res, RegFile.get, E.eval, BinOp.eval,
      hx8, hx19, hx9, show (1#64 : Word).toNat % 64 = 1 from rfl,
      bv_shr_ofNat (by omega : x15 < 2 ^ 64), show (2 : Nat) ^ 1 = 2 from rfl,
      bv_xor_one_ofNat (by omega : x15 / 2 < 2 ^ 64),
      bv_xor_one_ofNat (by omega : (x15 / 2) ^^^ 1 < 2 ^ 64)]
    rw [← @BitVec.xor_zero 64 (BitVec.ofNat 64 (((x15 / 2) ^^^ 1) ^^^ 1)),
      show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, BitVec.or_comm]
    change (if BitVec.ult ((BitVec.ofNat 64 who ^^^ BitVec.ofNat 64 who15) |||
        (BitVec.ofNat 64 (((x15 / 2) ^^^ 1) ^^^ 1) ^^^ BitVec.ofNat 64 0)) 1#64 then 1#64 else 0#64) = _
    rw [bv_ult_or_one_eq (by omega : who < 2 ^ 64) (by omega : who15 < 2 ^ 64)
      (by omega : (((x15 / 2) ^^^ 1) ^^^ 1) < 2 ^ 64) (by decide : 0 < 2 ^ 64)]
    have heq : (who = who15 ∧ (((x15 / 2) ^^^ 1) ^^^ 1) = 0) ↔ (who = who15 ∧ (x15 / 2) ^^^ 1 = 1) := by
      rw [xor1_twice_eq1 (by omega : x15 / 2 < 2)]
    simp only [heq]
  have hu4_5 : u4.getReg .x5 = BitVec.ofNat 64 (cw 0) := by
    simp only [hu4, SymState.toState_getReg, tmSymJ0RightPre.res, RegFile.get, E.eval, BinOp.eval, hx18, hpk]
    simpa [show (⟨0, (by decide : 0 < 3)⟩ : Fin 3) = 0 from rfl] using hcw0ext
  have hu4_10 : u4.getReg .x10 = BitVec.ofNat 64 (w0FtsGuard S_TERM 0 who 1) := by
    simp only [hu4, SymState.toState_getReg, tmSymJ0RightPre.res, RegFile.get, E.eval, BinOp.eval, hx19]
    have hpre : (0x4001003#64 : Word) = BitVec.ofNat 64 (TAG_FTS_GUARD + S_TERM * 2 ^ 8 + 0 * 2 ^ 13 + 2 ^ 26) := rfl
    rw [hpre]
    exact w0FtsGuard_idx1 S_TERM 0 who (by unfold S_TERM; decide) (by decide) hwho
  have hjal1 := tm_jal_ra_at (lo := 220) (w := 0xbadff0ef#32) (off := 0x1ffbac#21) (by decide)
    (by decide) rfl u4 hu4pc
  set u5 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 0x1ffbac#21) with hu5
  have hu5pc : u5.pc = SG_PC_fts_guard_opt := by
    change u4.pc + signExtend21 0x1ffbac#21 = SG_PC_fts_guard_opt; rw [hu4pc, SG_PC_fts_guard_opt]; decide
  have hu5_reg : ∀ r, r ≠ .x1 → u5.getReg r = u4.getReg r := fun r hr => by
    rw [hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hmem05 : ∀ a, u5.getMem a = s.getMem a := fun a => by rw [hu5, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem04]
  have hfgo := ftsGuardOpt_wire_spec S_TERM 0 who 1 pos CAPS_TERM_0 (cw 0) 6 false
    (decide (who = who15 ∧ (x15 / 2) ^^^ 1 = 1)) e5 (by unfold S_TERM; decide) (by decide) hwho (by decide)
    (by unfold CAPS_TERM_0; decide) hcw0 (by decide) spT (by omega) hspHi hspAl u5 hu5pc
    (by rw [hu5_reg .x2 (by decide)]; exact (hregs04 .x2 (by unfold tmJ1InnerClob tmInnerClob; decide)).trans hsp)
    (by rw [hu5_reg .x10 (by decide), hu4_10])
    (by rw [hu5_reg .x11 (by decide)]; simp only [hu4, SymState.toState_getReg, tmSymJ0RightPre.res, RegFile.get, E.eval, hx4])
    (by rw [hu5_reg .x12 (by decide)]; simp only [hu4, SymState.toState_getReg, tmSymJ0RightPre.res, RegFile.get, E.eval]; unfold CAPS_TERM_0; rfl)
    (by rw [hu5_reg .x13 (by decide), hu4_13]) (by rw [hu5_reg .x14 (by decide), hu4_14])
    (by rw [hu5_reg .x15 (by decide), hu4_15]) (by rw [hu5_reg .x16 (by decide), hu4_16])
    (by rw [hu5_reg .x17 (by decide)]; simp only [hu4, SymState.toState_getReg, tmSymJ0RightPre.res, RegFile.get, E.eval]; rfl)
    (by rw [hu5_reg .x5 (by decide), hu4_5])
    (by rw [hu5_reg .x6 (by decide)]; simp only [hu4, SymState.toState_getReg, tmSymJ0RightPre.res, RegFile.get, E.eval])
  have heqS : (if (decide (who = who15 ∧ (x15 / 2) ^^^ 1 = 1)) = true then some (cw 0) else none) =
      (if who = who15 ∧ (x15 / 2) ^^^ 1 = 1 then some (cw 0) else none) := by
    by_cases h : who = who15 ∧ (x15 / 2) ^^^ 1 = 1 <;> simp [h]
  rw [← heqS]
  refine (SimRun.steps_then (hst0.trans hjal1) hfgo).conseq (by unfold CAPS_TERM_0; decide) ?_
  rintro u6 gr c ⟨c', ⟨hu6pc, hu6_14, hu6_15, hu6_16, _, hCh, hregsF, hmemF, hst', hcyc', hblk', hcal'⟩, _, rfl⟩ _
  have hfgoSub : ∀ r, r ∈ ftsGuardOptClob → r ∈ tmJ1InnerClob := by unfold ftsGuardOptClob tmJ1InnerClob tmInnerClob; decide
  have hu5p : RegsPreserved [.x1] u4 u5 := fun r hr => hu5_reg r (by intro h; subst h; simp at hr)
  have hregs06 : RegsPreserved tmJ1InnerClob s u6 :=
    hregs04.trans (hu5p.trans hregsF (by unfold tmJ1InnerClob tmInnerClob; decide) hfgoSub) (fun _ h => h) (fun _ h => h)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hu6_14, hu6_15, hu6_16, (hCh rfl he5Ch).1, (hCh rfl he5Ch).2,
    hregs06, ?_, ?_⟩,
    by change 23 + 1 + c'.steps ≤ _; unfold CAPS_TERM_0 at hst'; omega,
    by change 23 + 1 + c'.cycles ≤ _; unfold CAPS_TERM_0 at hcyc'; omega,
    by simp [ExecCost.add, hblk', CAPS_TERM_0],
    by simp [ExecCost.add, hcal', CAPS_TERM_0]⟩
  · rw [hu6pc, hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu4pc]; decide
  · exact (hregs06 .x2 (by unfold tmJ1InnerClob tmInnerClob; decide)).trans hsp
  · exact (hregs06 .x4 (by unfold tmJ1InnerClob tmInnerClob; decide)).trans hx4
  · exact (hregs06 .x8 (by unfold tmJ1InnerClob tmInnerClob; decide)).trans hx8
  · exact (hregs06 .x9 (by unfold tmJ1InnerClob tmInnerClob; decide)).trans hx9
  · exact hregs06 .x18 (by unfold tmJ1InnerClob tmInnerClob; decide)
  · exact (hregs06 .x19 (by unfold tmJ1InnerClob tmInnerClob; decide)).trans hx19
  · exact (hregsF .x24 (by unfold ftsGuardOptClob; decide)).trans ((hu5_reg .x24 (by decide)).trans hu4_24)
  · exact (hregsF .x25 (by unfold ftsGuardOptClob; decide)).trans ((hu5_reg .x25 (by decide)).trans hu4_25)
  · exact (hregsF .x26 (by unfold ftsGuardOptClob; decide)).trans ((hu5_reg .x26 (by decide)).trans hu4_26)
  · by_cases h : who = who15 ∧ (x15 / 2) ^^^ 1 = 1 <;> simp [h] at hmemF ⊢; exact hmemF.1; exact hmemF.1
  · by_cases h : who = who15 ∧ (x15 / 2) ^^^ 1 = 1 <;> simp [h] at hmemF ⊢
    · exact fun a ha => (hmemF.2 a ha).trans (hmem05 a)
    · exact fun a ha => (hmemF.2 a ha).trans (hmem05 a)

set_option maxHeartbeats 800000 in
private theorem tmJ0_spec
    (pos who15 x15 who : Nat) (cw : Cw3) (e4 e5 : Node)
    (hpos : pos < 2 ^ 37) (hx : x15 < 4) (hwho15 : who15 < 512) (hwho : who < 512)
    (hcw0 : cw 0 ≤ 7) (hcw1 : cw 1 ≤ 7) (hcw2 : cw 2 ≤ 11) (he4Ch : InChain e4) (he5Ch : InChain e5)
    (spT : Word) (hspLo : 0x10000 + 48 ≤ spT.toNat) (hspHi : spT.toNat ≤ RODATA_LO) (hspAl : spT.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = 0x1e40#64) (hsp : s.getReg .x2 = spT)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 pos) (hx8 : s.getReg .x8 = BitVec.ofNat 64 x15)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 who15) (hx18 : s.getReg .x18 = (packCw3 cw).zeroExtend 64)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 who)
    (he4 : EbufSlotAt s 4 e4) (he5 : EbufSlotAt s 5 e5) :
    SimRun signImage s
      (ftsMergePairM pos S_TERM 0 who 0 CAPS_TERM_0 false
        (if who = who15 then some ((x15 / 2) ^^^ 1, cw 0) else none) e4 e5) 615
      (fun t res c =>
        (t.pc = (if who + 1 < 512 then 0x1b7c#64 else 0x1f50#64) ∧
         t.getReg .x2 = spT ∧
         t.getReg .x4 = BitVec.ofNat 64 pos ∧
         t.getReg .x8 = BitVec.ofNat 64 x15 ∧
         t.getReg .x9 = BitVec.ofNat 64 who15 ∧
         t.getReg .x18 = s.getReg .x18 ∧
         t.getReg .x19 = BitVec.ofNat 64 (who + 1) ∧
         RegsPreserved tmClob s t ∧
         InChain res.1 ∧
         RcurSlotAt t who res.1 ∧
         (if who = who15 then
            ∃ n0, res.2 = some n0 ∧ InChain n0 ∧ NarrSlotAt t 6 n0
          else
            res.2 = none) ∧
         MemEqOutside
           (if who = who15 then
              [(0x1000, 0x1040), (0x1200, 0x1220),
               (0x8000 + 32 * who, 0x8000 + 32 * who + 32),
               (0x20C0, 0x20E0), (spT.toNat - 48, spT.toNat)]
            else
              [(0x1000, 0x1040), (0x1200, 0x1220),
               (0x8000 + 32 * who, 0x8000 + 32 * who + 32)]) s t) ∧
        c.steps ≤ 615 ∧ c.cycles ≤ 645 + 15 * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 15 ∧ c.calls = 15) := by
  unfold ftsMergePairM
  simp only [Nat.mul_zero, Nat.zero_add, save_pair_eq]
  have h1 := tmJ0Left_spec pos who15 x15 who cw e4 hpos hx hwho15 hwho hcw0 hcw1 hcw2 he4Ch
    spT hspLo hspHi hspAl s hpc hsp hx4 hx8 hx9 hx18 hx19 he4
  have h2 := simRun_bind_cost h1 (m₂ := 280) (y₂ := 294 + 7 * ORACLE_QUERY_RISCV_CYCLES) (b₂ := 7) (k₂ := 7)
    (Q := fun u6 (pr : (Node × Node) × Option Node) =>
      u6.pc = 0x1ef0#64 ∧ u6.getReg .x2 = spT ∧ u6.getReg .x4 = BitVec.ofNat 64 pos ∧
      u6.getReg .x8 = BitVec.ofNat 64 x15 ∧ u6.getReg .x9 = BitVec.ofNat 64 who15 ∧
      u6.getReg .x18 = s.getReg .x18 ∧ u6.getReg .x19 = BitVec.ofNat 64 who ∧
      u6.getReg .x24 = nodeLo0 pr.1.1 ∧ u6.getReg .x25 = nodeLo1 pr.1.1 ∧
      u6.getReg .x26 = BitVec.ofNat 64 (nodeHiBit pr.1.1) ∧
      u6.getReg .x14 = nodeLo0 pr.1.2 ∧ u6.getReg .x15 = nodeLo1 pr.1.2 ∧
      u6.getReg .x16 = BitVec.ofNat 64 (nodeHiBit pr.1.2) ∧
      (if who = who15 then ∃ n0, pr.2 = some n0 ∧ InChain n0 ∧ NarrSlotAt u6 6 n0 else pr.2 = none) ∧
      RegsPreserved tmPairClob s u6 ∧
      MemEqOutside
        (if who = who15 then
           [(0x1000, 0x1040), (0x1200, 0x1220), (0x20C0, 0x20E0), (spT.toNat - 48, spT.toNat)]
         else [(0x1000, 0x1040), (0x1200, 0x1220)]) s u6)
    (fun u3 gL ⟨hu3pc, hu3sp, hu3_4, hu3_8, hu3_9, hu3_18, hu3_19,
        hu3_14, hu3_15, hu3_16, _, hsvLCh, hregs03, hsvL, hmem03⟩ => by
      have hinSub : ∀ r, r ∈ tmInnerClob → r ∈ tmPairClob := by unfold tmInnerClob tmPairClob tmJ1InnerClob; decide
      have hjSub : ∀ r, r ∈ tmJ1InnerClob → r ∈ tmPairClob := by unfold tmJ1InnerClob tmPairClob tmInnerClob; decide
      have he53 : EbufSlotAt u3 5 e5 := by
        by_cases hL : who = who15 ∧ (x15 / 2) ^^^ 1 = 0
        · simp only [hL, ↓reduceIte] at hmem03
          exact ebufSlotAt_of_frame he5 hmem03 (fun rng hr => by
            rcases List.mem_cons.mp hr with rfl | h1; right; omega
            rcases List.mem_cons.mp h1 with rfl | h2; right; omega
            rcases List.mem_cons.mp h2 with rfl | h3; left; omega
            simp at h3; subst h3; left; omega) (by decide)
        · simp only [hL, Bool.false_eq_true, ↓reduceIte] at hmem03
          exact ebufSlotAt_of_frame he5 hmem03 (fun rng hr => by
            rcases List.mem_cons.mp hr with rfl | h1; right; omega
            simp at h1; subst h1; right; omega) (by decide)
      have hR := tmJ0Right_spec pos who15 x15 who cw gL.1 e5 hpos hx hwho15 hwho hcw0 hcw1 hcw2 he5Ch
        spT hspLo hspHi hspAl u3 hu3pc hu3sp hu3_4 hu3_8 hu3_9 (hu3_18.trans hx18) hu3_19
        hu3_14 hu3_15 hu3_16 he53
      refine simRun_map_cost (f := fun gR => ((gL.1, gR.1), gL.2.or gR.2)) hR ?_
      exact fun u6 gR ⟨hu6pc, hu6sp, hu6_4, hu6_8, hu6_9, hu6_18, hu6_19,
          hu6_24, hu6_25, hu6_26, hu6_14, hu6_15, hu6_16, _, hsvRCh, hregs36, hsvR, hmem36⟩ => by
          refine ⟨hu6pc, hu6sp, hu6_4, hu6_8, hu6_9, hu6_18.trans hu3_18, hu6_19,
            hu6_24, hu6_25, hu6_26, hu6_14, hu6_15, hu6_16, ?_,
            (hregs03.trans hregs36 hinSub hjSub), ?_⟩
          · by_cases hw : who = who15
            · simp only [eq_true hw, ↓reduceIte]
              have hdiv : (x15 / 2) ^^^ 1 = 0 ∨ (x15 / 2) ^^^ 1 = 1 := by
                have : x15 / 2 = 0 ∨ x15 / 2 = 1 := by omega
                rcases this with h0 | h1
                · right; simp [h0]
                · left; simp [h1]
              rcases hdiv with hL | hR'
              · have hnR : ¬ (who = who15 ∧ (x15 / 2) ^^^ 1 = 1) := by omega
                have hL' : who = who15 ∧ (x15 / 2) ^^^ 1 = 0 := ⟨hw, hL⟩
                simp only [eq_true hL', ↓reduceIte] at hsvL; obtain ⟨n0, hgL2, hns⟩ := hsvL
                simp only [eq_false hnR, ↓reduceIte] at hsvR hmem36
                refine ⟨n0, by simp [hgL2, Option.or], hsvLCh n0 hgL2, ?_⟩
                exact narrSlotAt_of_frame hns hmem36 (fun rng hr => by
                  rcases List.mem_cons.mp hr with rfl | h1; right; decide
                  rcases List.mem_singleton.mp h1 with rfl; right; decide) (by decide)
              · have hnL : ¬ (who = who15 ∧ (x15 / 2) ^^^ 1 = 0) := by omega
                have hR'' : who = who15 ∧ (x15 / 2) ^^^ 1 = 1 := ⟨hw, hR'⟩
                simp only [eq_false hnL, ↓reduceIte] at hsvL
                simp only [eq_true hR'', ↓reduceIte] at hsvR; obtain ⟨n0, hgR2, hns⟩ := hsvR
                exact ⟨n0, by simp [hsvL, hgR2, Option.or], hsvRCh n0 hgR2, hns⟩
            · simp [hw] at hsvL hsvR ⊢; simp [hsvL, hsvR, Option.or]
          · by_cases hw : who = who15
            · simp only [eq_true hw, ↓reduceIte]
              by_cases hL : who = who15 ∧ (x15 / 2) ^^^ 1 = 0
              · have hnR : ¬ (who = who15 ∧ (x15 / 2) ^^^ 1 = 1) := by omega
                simp only [eq_true hL, ↓reduceIte] at hmem03; simp only [eq_false hnR, ↓reduceIte] at hmem36
                exact fun a ha => (hmem36 a (fun r hr => ha r (by simp at hr; rcases hr with rfl | rfl <;> simp))).trans (hmem03 a ha)
              · have hR'' : who = who15 ∧ (x15 / 2) ^^^ 1 = 1 := by
                  have : x15 / 2 = 0 ∨ x15 / 2 = 1 := by omega
                  rcases this with h0 | h1 <;> [exact ⟨hw, by simp [h0]⟩; exact absurd ⟨hw, by simp [h1]⟩ hL]
                simp only [eq_false hL, ↓reduceIte] at hmem03; simp only [eq_true hR'', ↓reduceIte] at hmem36
                exact fun a ha => (hmem36 a ha).trans (hmem03 a (fun r hr => ha r (by simp at hr; rcases hr with rfl | rfl <;> simp)))
            · simp only [hw, false_and, ↓reduceIte] at hmem03 hmem36 ⊢
              exact fun a ha => (hmem36 a ha).trans (hmem03 a ha))
  have hres := simRun_bind_cost h2 (m₂ := 59) (y₂ := 61 + ORACLE_QUERY_RISCV_CYCLES) (b₂ := 1) (k₂ := 1)
    (Q := fun t (res : Node × Option Node) =>
      t.pc = (if who + 1 < 512 then 0x1b7c#64 else 0x1f50#64) ∧
      t.getReg .x2 = spT ∧ t.getReg .x4 = BitVec.ofNat 64 pos ∧
      t.getReg .x8 = BitVec.ofNat 64 x15 ∧ t.getReg .x9 = BitVec.ofNat 64 who15 ∧
      t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = BitVec.ofNat 64 (who + 1) ∧
      RegsPreserved tmClob s t ∧ InChain res.1 ∧ RcurSlotAt t who res.1 ∧
      (if who = who15 then ∃ n0, res.2 = some n0 ∧ InChain n0 ∧ NarrSlotAt t 6 n0 else res.2 = none) ∧
      MemEqOutside
        (if who = who15 then
           [(0x1000, 0x1040), (0x1200, 0x1220),
            (0x8000 + 32 * who, 0x8000 + 32 * who + 32),
            (0x20C0, 0x20E0), (spT.toNat - 48, spT.toNat)]
         else [(0x1000, 0x1040), (0x1200, 0x1220), (0x8000 + 32 * who, 0x8000 + 32 * who + 32)]) s t)
    fun u6 pr ⟨hu6pc, hu6sp, hu6_4, hu6_8, hu6_9, hu6_18, hu6_19,
        hu6_24, hu6_25, hu6_26, hu6_14, hu6_15, hu6_16, hsv6, hregs06, hmem06⟩ => by
      have hsubP : CodeAt signImage 0x1ef0#64 tmBlkJ0PairPre := tm_code_sub (lo := 221) (len := 11) (by decide)
      have hstP : Steps signImage u6 11 11 (tmSymJ0PairPre.res.st.toState u6 (tmSymJ0PairPre.res.pc.eval u6)) :=
        Steps.of_eq (symRun_sound tmSymJ0PairPre hsubP u6 hu6pc trivial) rfl rfl
      set u7 := tmSymJ0PairPre.res.st.toState u6 (tmSymJ0PairPre.res.pc.eval u6) with hu7
      have hu7pc : u7.pc = 0x1f1c#64 := by simp only [hu7, SymState.toState_pc, tmSymJ0PairPre.res, E.eval]
      have hregs67 : RegsPreserved tmInnerClob u6 u7 := SymState.regsPreserved tmPresJ0PairPre u6 _
      have hmem67 : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil tmNilJ0PairPre u6 _
      have hw0node : u7.getReg .x10 = BitVec.ofNat 64 (w0FtsNode S_TERM 0 who 0) := by
        simp only [hu7, SymState.toState_getReg, tmSymJ0PairPre.res, RegFile.get, E.eval, BinOp.eval, hu6_19]
        have hpre : (0x1004#64 : Word) = BitVec.ofNat 64 (TAG_FTS_NODE + S_TERM * 2 ^ 8 + 0 * 2 ^ 13) := rfl
        rw [hpre]
        exact w0FtsNode_zero_pidx S_TERM 0 who (by unfold S_TERM; decide) (by decide) hwho
      have hw0lt : w0FtsNode S_TERM 0 who 0 < 2 ^ 40 := by unfold w0FtsNode TAG_FTS_NODE S_TERM; omega
      have hsubHA : CodeAt signImage 0x1f20#64 tmBlkJ0HoutArgs := tm_code_sub (lo := 233) (len := 2) (by decide)
      have htail := tmMergeTail_spec 232 (by decide) 0xd5cff0ef#32 0x1ff55c#21 (by decide) rfl (by decide)
        0xc58ff0ef#32 0x1ff458#21 (by decide) rfl (by decide)
        (fun x hx => by
          have hstA := Steps.of_eq (symRun_sound tmSymJ0HoutArgs hsubHA x hx trivial) rfl rfl
          refine ⟨_, hstA, by simp [SymState.toState_pc, tmSymJ0HoutArgs.res, E.eval],
            by simp [SymState.toState_getReg, tmSymJ0HoutArgs.res, RegFile.get, E.eval],
            by simp [SymState.toState_getReg, tmSymJ0HoutArgs.res, RegFile.get, E.eval],
            SymState.regsPreserved tmPresJ0HoutArgs x _, SymState.memEq_of_nil tmNilJ0HoutArgs x _⟩)
        (w0FtsNode S_TERM 0 who 0) pos hw0lt pr.1.1 pr.1.2 u7 hu7pc hw0node
        (by simp only [hu7, SymState.toState_getReg, tmSymJ0PairPre.res, RegFile.get, E.eval, hu6_4])
        (by simp only [hu7, SymState.toState_getReg, tmSymJ0PairPre.res, RegFile.get, E.eval, hu6_24])
        (by simp only [hu7, SymState.toState_getReg, tmSymJ0PairPre.res, RegFile.get, E.eval, hu6_25])
        (by simp only [hu7, SymState.toState_getReg, tmSymJ0PairPre.res, RegFile.get, E.eval, hu6_26])
        (by simp only [hu7, SymState.toState_getReg, tmSymJ0PairPre.res, RegFile.get, E.eval, hu6_14])
        (by simp only [hu7, SymState.toState_getReg, tmSymJ0PairPre.res, RegFile.get, E.eval, hu6_15])
        (by simp only [hu7, SymState.toState_getReg, tmSymJ0PairPre.res, RegFile.get, E.eval, hu6_16])
      rw [pairQuery_eq_wireFtsNode] at htail
      have hmt : SimRun signImage u6 (HashSpec.query (wireFtsNode pos S_TERM 0 who 0 pr.1.1 pr.1.2)) 50
          (fun u8 ans c =>
            (u8.pc = 0x1f2c#64 ∧
             u8.getReg .x14 = nodeLo0 (chainNodeOf ans) ∧
             u8.getReg .x15 = nodeLo1 (chainNodeOf ans) ∧
             u8.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (chainNodeOf ans)) ∧
             RegsPreserved tmInnerClob u6 u8 ∧
             MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] u6 u8) ∧
            c.steps ≤ 50 ∧ c.cycles ≤ 52 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1) :=
        simRun_steps_then_cost hstP (htail.conseq (le_refl _) fun u8 ans c ⟨hpc8, r14, r15, r16, hr78, hm78, hst, hcyc, hblk, hcal⟩ _ =>
          ⟨⟨hpc8, r14, r15, r16, hregs67.trans hr78 (fun _ h => h) (fun _ h => h),
            fun a ha => (hm78 a ha).trans (hmem67 a)⟩, hst, hcyc, hblk, hcal⟩)
      exact (simRun_bind_cost hmt (m₂ := 9) (y₂ := 9) (b₂ := 0) (k₂ := 0)
        fun u8 ans ⟨hu8pc, hu8_14, hu8_15, hu8_16, hregs68, hmem68⟩ => by
        have hinSub : ∀ r, r ∈ tmInnerClob → r ∈ tmPairClob := by unfold tmInnerClob tmPairClob tmJ1InnerClob; decide
        have hpSub : ∀ r, r ∈ tmPairClob → r ∈ tmClob := by unfold tmPairClob tmClob; decide
        have hu8_19 : u8.getReg .x19 = BitVec.ofNat 64 who := (hregs68 .x19 (by unfold tmInnerClob; decide)).trans hu6_19
        have hsubSL : CodeAt signImage 0x1f2c#64 tmBlkJ0StoreLoop := tm_code_sub (lo := 236) (len := 9) (by decide)
        have hvalRcur : ∀ off, off ≤ 16 → off % 8 = 0 →
            accessValid (rcurAddr who + BitVec.ofNat 64 off) 8 = true := by
          intro off hoff hal; refine accessValid_of_nat _ 8 ?_ ?_
          · rw [rcurAddr_add_toNat who off hwho (by omega)]; unfold MEMORY_BYTES; omega
          · rw [rcurAddr_add_toNat who off hwho (by omega)]; omega
        have hoblSL : tmSymJ0StoreLoop.res.obligs u8 := by
          have hv0 : accessValid (rcurAddr who + BitVec.ofNat 64 0) 8 = true := hvalRcur 0 (by decide) (by decide)
          have hv8 : accessValid (rcurAddr who + BitVec.ofNat 64 8) 8 = true := hvalRcur 8 (by decide) (by decide)
          have hv16 : accessValid (rcurAddr who + BitVec.ofNat 64 16) 8 = true := hvalRcur 16 (by decide) (by decide)
          simp only [Result.obligs, tmSymJ0StoreLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hu8_19, show (5#64 : Word).toNat % 64 = 5 from rfl,
            bv_who_rcur_off who 0 hwho (by decide), bv_who_rcur_off who 8 hwho (by decide), bv_who_rcur_off who 16 hwho (by decide)]
          simp only [hv0, hv8, hv16, true_and, and_true]
        have hstSL : Steps signImage u8 9 9 (tmSymJ0StoreLoop.res.st.toState u8 (tmSymJ0StoreLoop.res.pc.eval u8)) :=
          Steps.of_eq (symRun_sound tmSymJ0StoreLoop hsubSL u8 hu8pc hoblSL) rfl rfl
        refine simRun_of_steps_val_post (chainNodeOf ans, pr.2) hstSL ?_
        have hregsSL : RegsPreserved tmClob u8 (tmSymJ0StoreLoop.res.st.toState u8 (tmSymJ0StoreLoop.res.pc.eval u8)) :=
          SymState.regsPreserved tmPresJ0StoreLoop u8 _
        have hregs0SL : RegsPreserved tmClob s (tmSymJ0StoreLoop.res.st.toState u8 (tmSymJ0StoreLoop.res.pc.eval u8)) :=
          (hregs06.trans hregs68 hpSub (fun r hr => hpSub r (hinSub r hr))).trans hregsSL (fun _ h => h) (fun _ h => h)
        have hinc : BitVec.ofNat 64 who + 1#64 = BitVec.ofNat 64 (who + 1) := by
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
        have hne_rcur : ∀ a b : Nat, a ≤ 16 → b ≤ 16 → a ≠ b →
            rcurAddr who + BitVec.ofNat 64 a ≠ rcurAddr who + BitVec.ofNat 64 b := fun a b ha hb hab heq => by
          have h := congrArg BitVec.toNat heq
          rw [rcurAddr_add_toNat who a hwho (by omega), rcurAddr_add_toNat who b hwho (by omega)] at h; omega
        have hmemSL : MemEqOutside [(0x8000 + 32 * who, 0x8000 + 32 * who + 32)] u8
            (tmSymJ0StoreLoop.res.st.toState u8 (tmSymJ0StoreLoop.res.pc.eval u8)) :=
          SymState.memEqOutside u8 _ (by
            intro kv hkv addr had
            have hdisj : addr.toNat < 32768 + 32 * who ∨ 32768 + 32 * who + 32 ≤ addr.toNat :=
              had (0x8000 + 32 * who, 0x8000 + 32 * who + 32) List.mem_cons_self
            simp only [tmSymJ0StoreLoop.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
            rcases hkv with rfl | rfl | rfl <;>
              (simp only [Addr.eval, E.eval, BinOp.eval, hu8_19, show (5#64 : Word).toNat % 64 = 5 from rfl,
                bv_who_rcur_off who 0 hwho (by decide), bv_who_rcur_off who 8 hwho (by decide), bv_who_rcur_off who 16 hwho (by decide)];
               intro heq; have h := congrArg BitVec.toNat heq
               (first
               | rw [rcurAddr_add_toNat who 0 hwho (by decide)] at h
               | rw [rcurAddr_add_toNat who 8 hwho (by decide)] at h
               | rw [rcurAddr_add_toNat who 16 hwho (by decide)] at h)
               omega))
        refine ⟨?_, (hregs0SL .x2 (by unfold tmClob tmPairClob tmJ1InnerClob tmInnerClob; decide)).trans hsp,
          (hregs0SL .x4 (by unfold tmClob tmPairClob tmJ1InnerClob tmInnerClob; decide)).trans hx4,
          (hregs0SL .x8 (by unfold tmClob tmPairClob tmJ1InnerClob tmInnerClob; decide)).trans hx8,
          (hregs0SL .x9 (by unfold tmClob tmPairClob tmJ1InnerClob tmInnerClob; decide)).trans hx9,
          hregs0SL .x18 (by unfold tmClob tmPairClob tmJ1InnerClob tmInnerClob; decide),
          ?_, hregs0SL, inChain_chainNodeOf ans, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
        · simp only [SymState.toState_pc, tmSymJ0StoreLoop.res, E.eval, CmpOp.eval, BinOp.eval, hu8_19, hinc,
            bv_ult_nat_iff (by omega : who + 1 < 2 ^ 64) (by decide : 512 < 2 ^ 64)]
          by_cases hlt : who + 1 < 512 <;> simp [hlt]
        · simp only [SymState.toState_getReg, tmSymJ0StoreLoop.res, RegFile.get, E.eval, BinOp.eval, hu8_19, hinc]
        · rw [← BitVec.add_zero (rcurAddr who)]
          simp only [SymState.toState_getMem, tmSymJ0StoreLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
            hu8_19, show (5#64 : Word).toNat % 64 = 5 from rfl,
            bv_who_rcur_off who 0 hwho (by decide), bv_who_rcur_off who 8 hwho (by decide), bv_who_rcur_off who 16 hwho (by decide), hu8_14]
          repeat' first | rw [ite_true] | rw [if_neg (hne_rcur _ _ (by decide) (by decide) (by decide))]
          try rfl
        · simp only [SymState.toState_getMem, tmSymJ0StoreLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
            hu8_19, show (5#64 : Word).toNat % 64 = 5 from rfl,
            bv_who_rcur_off who 0 hwho (by decide), bv_who_rcur_off who 8 hwho (by decide), bv_who_rcur_off who 16 hwho (by decide), hu8_15]
          repeat' first | rw [ite_true] | rw [if_neg (hne_rcur _ _ (by decide) (by decide) (by decide))]
          try rfl
        · simp only [SymState.toState_getMem, tmSymJ0StoreLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
            hu8_19, show (5#64 : Word).toNat % 64 = 5 from rfl,
            bv_who_rcur_off who 0 hwho (by decide), bv_who_rcur_off who 8 hwho (by decide), bv_who_rcur_off who 16 hwho (by decide), hu8_16]
          repeat' first | rw [ite_true] | rw [if_neg (hne_rcur _ _ (by decide) (by decide) (by decide))]
          try rfl
        · by_cases h : who = who15
          · simp only [eq_true h, ↓reduceIte] at hsv6 ⊢
            obtain ⟨n0, hpr2, hnCh, hns⟩ := hsv6
            refine ⟨n0, hpr2, hnCh, ?_⟩
            exact narrSlotAt_of_frame (narrSlotAt_of_frame hns hmem68 (fun rng hr => by
              rcases List.mem_cons.mp hr with rfl | h1; right; decide; rcases List.mem_singleton.mp h1 with rfl; right; decide) (by decide))
              hmemSL (fun rng hr => by rcases List.mem_singleton.mp hr with rfl; left; omega) (by decide)
          · simp only [eq_false h, ↓reduceIte] at hsv6 ⊢; exact hsv6
        · by_cases h : who = who15
          · simp only [eq_true h, ↓reduceIte] at hmem06 ⊢
            intro a ha
            rw [hmemSL a (fun r hr => by rcases List.mem_singleton.mp hr with rfl; exact ha _ (by simp)),
                hmem68 a (fun r hr => by rcases List.mem_cons.mp hr with rfl | h1; exact ha _ (by simp); rcases List.mem_singleton.mp h1 with rfl; exact ha _ (by simp)),
                hmem06 a (fun r hr => by
                  rcases List.mem_cons.mp hr with rfl | h1; exact ha _ (by simp)
                  rcases List.mem_cons.mp h1 with rfl | h2; exact ha _ (by simp)
                  rcases List.mem_cons.mp h2 with rfl | h3; exact ha _ (by simp)
                  rcases List.mem_singleton.mp h3 with rfl; exact ha _ (by simp))]
          · simp only [eq_false h, ↓reduceIte] at hmem06 ⊢
            intro a ha
            rw [hmemSL a (fun r hr => by rcases List.mem_singleton.mp hr with rfl; exact ha _ (by simp)),
                hmem68 a (fun r hr => by rcases List.mem_cons.mp hr with rfl | h1; exact ha _ (by simp); rcases List.mem_singleton.mp h1 with rfl; exact ha _ (by simp)),
                hmem06 a (fun r hr => by rcases List.mem_cons.mp hr with rfl | h1; exact ha _ (by simp); rcases List.mem_singleton.mp h1 with rfl; exact ha _ (by simp))]).conseq
        (by decide) fun t res c ⟨hp, hst, hcyc, hblk, hcal⟩ _ => ⟨hp, by omega, by omega, hblk, hcal⟩
  have hcomp :
      (do
        let pr ← (do
          let gL ← ftsGuardWithSave pos S_TERM 0 who 0 CAPS_TERM_0 false
            (if who = who15 ∧ x15 / 2 ^^^ 1 = 0 then some (cw 0) else none) e4
          let a ← ftsGuardWithSave pos S_TERM 0 who 1 CAPS_TERM_0 false
            (if who = who15 ∧ x15 / 2 ^^^ 1 = 1 then some (cw 0) else none) e5
          pure ((gL.1, a.1), gL.2.or a.2))
        let ans ← HashSpec.query (wireFtsNode pos S_TERM 0 who 0 pr.1.1 pr.1.2)
        pure (chainNodeOf ans, pr.2)) =
      ftsMergePairM pos S_TERM 0 who 0 CAPS_TERM_0 false
        (if who = who15 then some (x15 / 2 ^^^ 1, cw 0) else none) e4 e5 := by
    by_cases hw : who = who15 <;> simp [ftsMergePairM, hw, eq_comm, bind_assoc, pure_bind]
  rw [hcomp] at hres
  refine hres.conseq (le_refl _) ?_
  rintro t res c ⟨hp, hst, hcyc, hblk, hcal⟩ _
  exact ⟨hp, by omega, by omega, by omega, by omega⟩

set_option maxHeartbeats 800000 in
private theorem tmLeafPair_spec
    (skSeed : BitVec 128) (pos who15 x15 who p : Nat) (cw : Cw3)
    (hpos : pos < 2 ^ 37) (hx : x15 < 4) (hwho15 : who15 < 512) (hwho : who < 512) (hp : p < 2)
    (hcw0 : cw 0 ≤ 7) (hcw1 : cw 1 ≤ 7) (hcw2 : cw 2 ≤ 11)
    (spT : Word) (hspLo : 0x10000 + 48 ≤ spT.toNat) (hspHi : spT.toNat ≤ RODATA_LO) (hspAl : spT.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = 0x1b80#64) (hsp : s.getReg .x2 = spT)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 pos) (hx8 : s.getReg .x8 = BitVec.ofNat 64 x15)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 who15) (hx18 : s.getReg .x18 = (packCw3 cw).zeroExtend 64)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 who) (hx20 : s.getReg .x20 = BitVec.ofNat 64 (2 * p))
    (hsk : SkSeedAt s skSeed) :
    SimRun signImage s
      (do
        let pk ← HashSpec.query (wireFtsPrf pos who p skSeed)
        let (eL, svL) ← tmLeafM pos who (2 * p) (if who = who15 ∧ 2 * p = x15 then some (cw 2) else none)
          (seedNode (pk.extractLsb' 0 128))
        let (eR, svR) ← tmLeafM pos who (2 * p + 1) (if who = who15 ∧ 2 * p + 1 = x15 then some (cw 2) else none)
          (seedNode (pk.extractLsb' 128 128))
        pure ((eL, eR), svL.or svR)) 912
      (fun t res c =>
        (t.pc = (if p + 1 < 2 then 0x1b80#64 else 0x1cf0#64) ∧
         t.getReg .x2 = spT ∧
         t.getReg .x4 = BitVec.ofNat 64 pos ∧
         t.getReg .x8 = BitVec.ofNat 64 x15 ∧
         t.getReg .x9 = BitVec.ofNat 64 who15 ∧
         t.getReg .x18 = s.getReg .x18 ∧
         t.getReg .x19 = BitVec.ofNat 64 who ∧
         t.getReg .x20 = BitVec.ofNat 64 (2 * p + 2) ∧
         RegsPreserved tmLeafClob s t ∧
         InChain res.1.1 ∧ InChain res.1.2 ∧
         EbufSlotAt t (2 * p) res.1.1 ∧ EbufSlotAt t (2 * p + 1) res.1.2 ∧
         (if who = who15 ∧ x15 / 2 = p then
            ∃ nL, res.2 = some nL ∧ InStep1 nL ∧ NarrSlotAt t 4 nL
          else res.2 = none) ∧
         MemEqOutside
           (if who = who15 ∧ x15 / 2 = p then
              [(0x1000, 0x1040), (0x1200, 0x1220),
               (0x1400 + 32 * (2 * p), 0x1400 + 32 * (2 * p) + 32),
               (0x1400 + 32 * (2 * p + 1), 0x1400 + 32 * (2 * p + 1) + 32),
               (0x1800, 0x1820), (0x2080, 0x20A0), (spT.toNat - 48, spT.toNat)]
            else
              [(0x1000, 0x1040), (0x1200, 0x1220),
               (0x1400 + 32 * (2 * p), 0x1400 + 32 * (2 * p) + 32),
               (0x1400 + 32 * (2 * p + 1), 0x1400 + 32 * (2 * p + 1) + 32),
               (0x1800, 0x1820)]) s t) ∧
        c.steps ≤ 912 ∧ c.cycles ≤ 978 + 25 * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 25 ∧ c.calls = 25) := by
  have hsubI : ∀ r, r ∈ tmInnerClob → r ∈ tmLeafClob := by unfold tmInnerClob tmLeafClob; decide
  have hprf := tmPrfStep_spec skSeed pos who (2 * p) hpos hwho (by omega) (by omega) s hpc hx4 hx19 hx20 hsk
  have hdiv2 : (2 * p) / 2 = p := by omega
  rw [hdiv2] at hprf
  have hStepL := simRun_bind_cost hprf (m₂ := 435) (y₂ := 468 + 12 * ORACLE_QUERY_RISCV_CYCLES) (b₂ := 12) (k₂ := 12)
    (Q := fun u2 (pr : BitVec 256 × (Node × Option Node)) =>
      u2.pc = 0x1b80#64 ∧ u2.getReg .x2 = spT ∧ u2.getReg .x4 = BitVec.ofNat 64 pos ∧
      u2.getReg .x8 = BitVec.ofNat 64 x15 ∧ u2.getReg .x9 = BitVec.ofNat 64 who15 ∧
      u2.getReg .x18 = s.getReg .x18 ∧ u2.getReg .x19 = BitVec.ofNat 64 who ∧
      u2.getReg .x20 = BitVec.ofNat 64 (2 * p + 1) ∧
      u2.getMem ADDR_PRF_CACHE = (pr.1.extractLsb' 128 128).extractLsb' 0 64 ∧
      u2.getMem (ADDR_PRF_CACHE + 8#64) = (pr.1.extractLsb' 128 128).extractLsb' 64 64 ∧
      InChain pr.2.1 ∧ EbufSlotAt u2 (2 * p) pr.2.1 ∧
      (if who = who15 ∧ 2 * p = x15 then ∃ nL, pr.2.2 = some nL ∧ InStep1 nL ∧ NarrSlotAt u2 4 nL else pr.2.2 = none) ∧
      RegsPreserved tmLeafClob s u2 ∧
      MemEqOutside
        (if who = who15 ∧ 2 * p = x15 then
           [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400 + 32 * (2 * p), 0x1400 + 32 * (2 * p) + 32),
            (0x1800, 0x1820), (0x2080, 0x20A0), (spT.toNat - 48, spT.toNat)]
         else [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400 + 32 * (2 * p), 0x1400 + 32 * (2 * p) + 32),
            (0x1800, 0x1820)]) s u2)
    (fun u1 pk ⟨hu1pc, hu1_14, hu1_15, hu1_16, hca0, hca1, hregs01, hmem01⟩ => by
      have hu1sp : u1.getReg .x2 = spT := (hregs01 .x2 (by unfold tmInnerClob; decide)).trans hsp
      have hu1_4 : u1.getReg .x4 = BitVec.ofNat 64 pos := (hregs01 .x4 (by unfold tmInnerClob; decide)).trans hx4
      have hu1_8 : u1.getReg .x8 = BitVec.ofNat 64 x15 := (hregs01 .x8 (by unfold tmInnerClob; decide)).trans hx8
      have hu1_9 : u1.getReg .x9 = BitVec.ofNat 64 who15 := (hregs01 .x9 (by unfold tmInnerClob; decide)).trans hx9
      have hu1_18 : u1.getReg .x18 = (packCw3 cw).zeroExtend 64 := (hregs01 .x18 (by unfold tmInnerClob; decide)).trans hx18
      have hu1_19 : u1.getReg .x19 = BitVec.ofNat 64 who := (hregs01 .x19 (by unfold tmInnerClob; decide)).trans hx19
      have hu1_20 : u1.getReg .x20 = BitVec.ofNat 64 (2 * p) := (hregs01 .x20 (by unfold tmInnerClob; decide)).trans hx20
      have hL := tmLeafBody_spec pos who15 x15 who (2 * p) cw hpos hx hwho15 hwho (by omega)
        (by omega) (by omega) hcw2 (seedNode (pk.extractLsb' 0 128)) (inStep1_seedNode _)
        spT hspLo hspHi hspAl u1 hu1pc hu1sp hu1_4 hu1_8 hu1_9 hu1_18 hu1_19 hu1_20 hu1_14 hu1_15 hu1_16
      have heq : (if who = who15 ∧ 2 * p = x15 then some (cw 2) else none) =
          (if who = who15 ∧ x15 = 2 * p then some (cw 2) else none) := by
        simp [eq_comm]
      have hL' : SimRun signImage u1
          (tmLeafM pos who (2 * p) (if who = who15 ∧ 2 * p = x15 then some (cw 2) else none)
            (seedNode (pk.extractLsb' 0 128))) 435
          (fun u2 r c => tmLeafPost pos who15 x15 who (2 * p) spT u1 u2 r ∧
            c.steps ≤ 435 ∧ c.cycles ≤ 468 + 12 * ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 12 ∧ c.calls = 12) := by
        exact hL
      refine simRun_map_cost (f := fun r => (pk, r)) hL' ?_
      exact fun u2 r ⟨hu2pc, hu2sp, hu2_4, hu2_8, hu2_9, hu2_18, hu2_19, hu2_20, hregs12, hr1Ch, hebufL, hrN, hmem12⟩ => by
          have hlt4 : 2 * p + 1 < 4 := by omega
          simp only [hlt4, ↓reduceIte] at hu2pc
          have hdisj180 : ∀ a, a = ADDR_PRF_CACHE ∨ a = ADDR_PRF_CACHE + 8#64 →
              u2.getMem a = u1.getMem a := fun a ha => by
            have hno : ∀ rng ∈ ([(0x1000, 0x1040), (0x1200, 0x1220),
                (0x1400 + 32 * (2 * p), 0x1400 + 32 * (2 * p) + 32),
                (0x2080, 0x20A0), (spT.toNat - 48, spT.toNat)] : List (Nat × Nat)),
                a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
              have hat : a.toNat = 0x1800 ∨ a.toNat = 0x1808 := by
                rcases ha with rfl | rfl; left; rfl; right; rfl
              intro rng hr
              rcases List.mem_cons.mp hr with rfl | h1; right; omega
              rcases List.mem_cons.mp h1 with rfl | h2; right; omega
              rcases List.mem_cons.mp h2 with rfl | h3; right; omega
              rcases List.mem_cons.mp h3 with rfl | h4; left; omega
              rcases List.mem_singleton.mp h4 with rfl; left; omega
            by_cases hw : who = who15 ∧ 2 * p = x15
            · simp only [eq_true hw, ↓reduceIte] at hmem12
              exact hmem12 a (fun rng hr => hno rng (by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp))
            · simp only [eq_false hw, ↓reduceIte] at hmem12
              exact hmem12 a (fun rng hr => hno rng (by simp at hr; rcases hr with rfl | rfl | rfl <;> simp))
          refine ⟨hu2pc, hu2sp, hu2_4, hu2_8, hu2_9, hu2_18.trans ((hregs01 .x18 (by unfold tmInnerClob; decide))),
            hu2_19, hu2_20, (hdisj180 _ (Or.inl rfl)).trans hca0, (hdisj180 _ (Or.inr rfl)).trans hca1,
            hr1Ch, hebufL, ?_, hregs01.trans hregs12 hsubI (fun _ h => h), ?_⟩
          · by_cases hw : who = who15 ∧ 2 * p = x15
            · simp only [eq_true hw, ↓reduceIte] at hrN ⊢; exact hrN
            · simp only [eq_false hw, ↓reduceIte] at hrN ⊢; exact hrN
          · by_cases hw : who = who15 ∧ 2 * p = x15
            · simp only [eq_true hw, ↓reduceIte] at hmem12 ⊢
              intro a ha
              rw [hmem12 a (fun r hr => ha r (by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp)),
                  hmem01 a (fun r hr => ha r (by simp at hr; rcases hr with rfl | rfl | rfl <;> simp))]
            · simp only [eq_false hw, ↓reduceIte] at hmem12 ⊢
              intro a ha
              rw [hmem12 a (fun r hr => ha r (by simp at hr; rcases hr with rfl | rfl | rfl <;> simp)),
                  hmem01 a (fun r hr => ha r (by simp at hr; rcases hr with rfl | rfl | rfl <;> simp))])
  have hres := simRun_bind_cost hStepL (m₂ := 442) (y₂ := 475 + 12 * ORACLE_QUERY_RISCV_CYCLES) (b₂ := 12) (k₂ := 12)
    (Q := fun t (res : (Node × Node) × Option Node) =>
      t.pc = (if p + 1 < 2 then 0x1b80#64 else 0x1cf0#64) ∧
      t.getReg .x2 = spT ∧ t.getReg .x4 = BitVec.ofNat 64 pos ∧
      t.getReg .x8 = BitVec.ofNat 64 x15 ∧ t.getReg .x9 = BitVec.ofNat 64 who15 ∧
      t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = BitVec.ofNat 64 who ∧
      t.getReg .x20 = BitVec.ofNat 64 (2 * p + 2) ∧
      RegsPreserved tmLeafClob s t ∧
      InChain res.1.1 ∧ InChain res.1.2 ∧
      EbufSlotAt t (2 * p) res.1.1 ∧ EbufSlotAt t (2 * p + 1) res.1.2 ∧
      (if who = who15 ∧ x15 / 2 = p then
         ∃ nL, res.2 = some nL ∧ InStep1 nL ∧ NarrSlotAt t 4 nL
       else res.2 = none) ∧
      MemEqOutside
        (if who = who15 ∧ x15 / 2 = p then
           [(0x1000, 0x1040), (0x1200, 0x1220),
            (0x1400 + 32 * (2 * p), 0x1400 + 32 * (2 * p) + 32),
            (0x1400 + 32 * (2 * p + 1), 0x1400 + 32 * (2 * p + 1) + 32),
            (0x1800, 0x1820), (0x2080, 0x20A0), (spT.toNat - 48, spT.toNat)]
         else
           [(0x1000, 0x1040), (0x1200, 0x1220),
            (0x1400 + 32 * (2 * p), 0x1400 + 32 * (2 * p) + 32),
            (0x1400 + 32 * (2 * p + 1), 0x1400 + 32 * (2 * p + 1) + 32),
            (0x1800, 0x1820)]) s t)
    fun u2 pr ⟨hu2pc, hu2sp, hu2_4, hu2_8, hu2_9, hu2_18, hu2_19, hu2_20, hca0, hca1,
        heLCh, hebufL, hsvL, hregs02, hmem02⟩ => by
      obtain ⟨u3, hstC, hu3pc, hu3_14, hu3_15, hu3_16, hregs23, hmem23⟩ :=
        tmCachedLoad_steps (2 * p + 1) (by omega) (by omega) (pr.1.extractLsb' 128 128) u2 hu2pc hu2_20 hca0 hca1
      have hu3sp : u3.getReg .x2 = spT := (hregs23 .x2 (by unfold tmInnerClob; decide)).trans hu2sp
      have hu3_4 : u3.getReg .x4 = BitVec.ofNat 64 pos := (hregs23 .x4 (by unfold tmInnerClob; decide)).trans hu2_4
      have hu3_8 : u3.getReg .x8 = BitVec.ofNat 64 x15 := (hregs23 .x8 (by unfold tmInnerClob; decide)).trans hu2_8
      have hu3_9 : u3.getReg .x9 = BitVec.ofNat 64 who15 := (hregs23 .x9 (by unfold tmInnerClob; decide)).trans hu2_9
      have hu3_18 : u3.getReg .x18 = (packCw3 cw).zeroExtend 64 := (hregs23 .x18 (by unfold tmInnerClob; decide)).trans (hu2_18.trans hx18)
      have hu3_19 : u3.getReg .x19 = BitVec.ofNat 64 who := (hregs23 .x19 (by unfold tmInnerClob; decide)).trans hu2_19
      have hu3_20 : u3.getReg .x20 = BitVec.ofNat 64 (2 * p + 1) := (hregs23 .x20 (by unfold tmInnerClob; decide)).trans hu2_20
      have hR := tmLeafBody_spec pos who15 x15 who (2 * p + 1) cw hpos hx hwho15 hwho (by omega)
        (by omega) (by omega) hcw2 (seedNode (pr.1.extractLsb' 128 128)) (inStep1_seedNode _)
        spT hspLo hspHi hspAl u3 hu3pc hu3sp hu3_4 hu3_8 hu3_9 hu3_18 hu3_19 hu3_20 hu3_14 hu3_15 hu3_16
      have heqR : (if who = who15 ∧ 2 * p + 1 = x15 then some (cw 2) else none) =
          (if who = who15 ∧ x15 = 2 * p + 1 then some (cw 2) else none) := by
        simp [eq_comm]
      have hR' : SimRun signImage u3
          (tmLeafM pos who (2 * p + 1) (if who = who15 ∧ 2 * p + 1 = x15 then some (cw 2) else none)
            (seedNode (pr.1.extractLsb' 128 128))) 435
          (fun t r c => tmLeafPost pos who15 x15 who (2 * p + 1) spT u3 t r ∧
            c.steps ≤ 435 ∧ c.cycles ≤ 468 + 12 * ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 12 ∧ c.calls = 12) := by
        exact hR
      have hRstep := simRun_steps_then_cost hstC hR'
      refine simRun_map_cost (f := fun rR => ((pr.2.1, rR.1), pr.2.2.or rR.2)) hRstep ?_
      exact fun t rR ⟨htpc, htsp, ht_4, ht_8, ht_9, ht_18, ht_19, ht_20, hregs3t, hrRCh, hebufR, hrRN, hmem3t⟩ => by
          have hregs2t : RegsPreserved tmLeafClob u2 t :=
            (hregs23.trans hregs3t hsubI (fun _ h => h))
          have hebufL_t : EbufSlotAt t (2 * p) pr.2.1 := by
            have hno : ∀ rng ∈ ([(0x1000, 0x1040), (0x1200, 0x1220),
                (0x1400 + 32 * (2 * p + 1), 0x1400 + 32 * (2 * p + 1) + 32),
                (0x2080, 0x20A0), (spT.toNat - 48, spT.toNat)] : List (Nat × Nat)),
                0x1400 + 32 * (2 * p) + 32 ≤ rng.1 ∨ rng.2 ≤ 0x1400 + 32 * (2 * p) := by
              intro rng hr
              rcases List.mem_cons.mp hr with rfl | h1; right; omega
              rcases List.mem_cons.mp h1 with rfl | h2; right; omega
              rcases List.mem_cons.mp h2 with rfl | h3; left; omega
              rcases List.mem_cons.mp h3 with rfl | h4; left; omega
              rcases List.mem_singleton.mp h4 with rfl; left; omega
            by_cases hw : who = who15 ∧ 2 * p + 1 = x15
            · simp only [eq_true hw, ↓reduceIte] at hmem3t
              exact ebufSlotAt_of_frame (ebufSlotAt_of_frame (rs := []) hebufL (fun a _ => hmem23 a) (fun _ h => by cases h) (by omega))
                hmem3t (fun rng hr => hno rng (by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp)) (by omega)
            · simp only [eq_false hw, ↓reduceIte] at hmem3t
              exact ebufSlotAt_of_frame (ebufSlotAt_of_frame (rs := []) hebufL (fun a _ => hmem23 a) (fun _ h => by cases h) (by omega))
                hmem3t (fun rng hr => hno rng (by simp at hr; rcases hr with rfl | rfl | rfl <;> simp)) (by omega)
          refine ⟨?_, htsp, ht_4, ht_8, ht_9, ht_18.trans ((hregs23 .x18 (by unfold tmInnerClob; decide)).trans hu2_18),
            ht_19, ht_20, hregs02.trans hregs2t (fun _ h => h) (fun _ h => h),
            heLCh, hrRCh, hebufL_t, hebufR, ?_, ?_⟩
          · rw [htpc]
            by_cases hlt : p + 1 < 2 <;> simp [hlt, show (2 * p + 1 + 1 < 4) ↔ (p + 1 < 2) by omega]
          · by_cases hw : who = who15
            · by_cases hdiv : x15 / 2 = p
              · simp only [eq_true (⟨hw, hdiv⟩ : who = who15 ∧ x15 / 2 = p), ↓reduceIte]
                have hcas : 2 * p = x15 ∨ 2 * p + 1 = x15 := by omega
                rcases hcas with hL | hR''
                · have hnR : ¬ (who = who15 ∧ 2 * p + 1 = x15) := by omega
                  have hL' : who = who15 ∧ 2 * p = x15 := ⟨hw, hL⟩
                  simp only [eq_true hL', ↓reduceIte] at hsvL; obtain ⟨nL, hpr2, hnL, hns⟩ := hsvL
                  simp only [eq_false hnR, ↓reduceIte] at hrRN hmem3t
                  refine ⟨nL, by simp [hpr2, Option.or], hnL, ?_⟩
                  exact narrSlotAt_of_frame (narrSlotAt_of_frame (rs := []) hns (fun a _ => hmem23 a)
                    (fun _ h => by cases h) (by decide)) hmem3t (fun rng hr => by
                      rcases List.mem_cons.mp hr with rfl | h1; right; decide
                      rcases List.mem_cons.mp h1 with rfl | h2; right; decide
                      rcases List.mem_singleton.mp h2 with rfl; right; omega) (by decide)
                · have hnL : ¬ (who = who15 ∧ 2 * p = x15) := by omega
                  have hR''' : who = who15 ∧ 2 * p + 1 = x15 := ⟨hw, hR''⟩
                  simp only [eq_false hnL, ↓reduceIte] at hsvL
                  simp only [eq_true hR''', ↓reduceIte] at hrRN
                  obtain ⟨nL, hrR2, hnL, hns⟩ := hrRN
                  exact ⟨nL, by simp [hsvL, hrR2, Option.or], hnL, hns⟩
              · have hnL : ¬ (who = who15 ∧ 2 * p = x15) := by omega
                have hnR : ¬ (who = who15 ∧ 2 * p + 1 = x15) := by omega
                simp only [eq_false (by omega : ¬ (who = who15 ∧ x15 / 2 = p)), ↓reduceIte,
                  eq_false hnL, eq_false hnR] at hsvL hrRN ⊢
                simp [hsvL, hrRN, Option.or]
            · simp [hw] at hsvL hrRN ⊢; simp [hsvL, hrRN, Option.or]
          · by_cases hw : who = who15
            · by_cases hdiv : x15 / 2 = p
              · simp only [eq_true (⟨hw, hdiv⟩ : who = who15 ∧ x15 / 2 = p), ↓reduceIte]
                by_cases hL : who = who15 ∧ 2 * p = x15
                · have hnR : ¬ (who = who15 ∧ 2 * p + 1 = x15) := by omega
                  simp only [eq_true hL, ↓reduceIte] at hmem02; simp only [eq_false hnR, ↓reduceIte] at hmem3t
                  exact fun a ha => (hmem3t a (fun r hr => ha r (by simp at hr; rcases hr with rfl | rfl | rfl <;> simp))).trans
                    ((hmem23 a).trans (hmem02 a (fun r hr => ha r (by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))))
                · have hR'' : who = who15 ∧ 2 * p + 1 = x15 := ⟨hw, by omega⟩
                  simp only [eq_false hL, ↓reduceIte] at hmem02; simp only [eq_true hR'', ↓reduceIte] at hmem3t
                  exact fun a ha => (hmem3t a (fun r hr => ha r (by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp))).trans
                    ((hmem23 a).trans (hmem02 a (fun r hr => ha r (by simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> simp))))
              · have hnL : ¬ (who = who15 ∧ 2 * p = x15) := by omega
                have hnR : ¬ (who = who15 ∧ 2 * p + 1 = x15) := by omega
                simp only [eq_false (by omega : ¬ (who = who15 ∧ x15 / 2 = p)), ↓reduceIte,
                  eq_false hnL, eq_false hnR] at hmem02 hmem3t ⊢
                exact fun a ha => (hmem3t a (fun r hr => ha r (by simp at hr; rcases hr with rfl | rfl | rfl <;> simp))).trans
                  ((hmem23 a).trans (hmem02 a (fun r hr => ha r (by simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> simp))))
            · simp only [hw, false_and, ↓reduceIte] at hmem02 hmem3t ⊢
              exact fun a ha => (hmem3t a (fun r hr => ha r (by simp at hr; rcases hr with rfl | rfl | rfl <;> simp))).trans
                ((hmem23 a).trans (hmem02 a (fun r hr => ha r (by simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> simp))))
  have hcomp :
      ((do
        let pr ← (do
          let pk ← (HashSpec.query (wireFtsPrf pos who p skSeed) : OracleComp HashSpec _)
          let a ← tmLeafM pos who (2 * p) (if who = who15 ∧ 2 * p = x15 then some (cw 2) else none)
            (seedNode (BitVec.extractLsb' 0 128 pk))
          pure (pk, a))
        let a ← tmLeafM pos who (2 * p + 1) (if who = who15 ∧ 2 * p + 1 = x15 then some (cw 2) else none)
          (seedNode (BitVec.extractLsb' 128 128 pr.1))
        pure ((pr.2.1, a.1), pr.2.2.or a.2)) : OracleComp HashSpec _) =
      ((do
        let pk ← (HashSpec.query (wireFtsPrf pos who p skSeed) : OracleComp HashSpec _)
        let (eL, svL) ← tmLeafM pos who (2 * p) (if who = who15 ∧ 2 * p = x15 then some (cw 2) else none)
          (seedNode (pk.extractLsb' 0 128))
        let (eR, svR) ← tmLeafM pos who (2 * p + 1) (if who = who15 ∧ 2 * p + 1 = x15 then some (cw 2) else none)
          (seedNode (pk.extractLsb' 128 128))
        pure ((eL, eR), svL.or svR)) : OracleComp HashSpec _) := by
    simp [bind_assoc, pure_bind]
  rw [hcomp] at hres
  refine hres.conseq (le_refl _) ?_
  rintro t res c ⟨hp, hst, hcyc, hblk, hcal⟩ _
  exact ⟨hp, by omega, by omega, by omega, by omega⟩

private theorem tmOwner_spec
    (skSeed : BitVec 128) (pos who15 x15 who : Nat) (cw : Cw3)
    (hpos : pos < 2 ^ 37) (hx : x15 < 4) (hwho15 : who15 < 512) (hwho : who < 512)
    (hcw0 : cw 0 ≤ 7) (hcw1 : cw 1 ≤ 7) (hcw2 : cw 2 ≤ 11)
    (spT : Word) (hspLo : 0x10000 + 48 ≤ spT.toNat) (hspHi : spT.toNat ≤ RODATA_LO) (hspAl : spT.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = 0x1b7c#64) (hsp : s.getReg .x2 = spT)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 pos) (hx8 : s.getReg .x8 = BitVec.ofNat 64 x15)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 who15) (hx18 : s.getReg .x18 = (packCw3 cw).zeroExtend 64)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 who) (hsk : SkSeedAt s skSeed) :
    SimRun signImage s
      (ftsTermOwnerM skSeed pos who (if who = who15 then some x15 else none) cw) 3701
      (fun t res c =>
        (t.pc = (if who + 1 < 512 then 0x1b7c#64 else 0x1f50#64) ∧
         t.getReg .x2 = spT ∧
         t.getReg .x4 = BitVec.ofNat 64 pos ∧
         t.getReg .x8 = BitVec.ofNat 64 x15 ∧
         t.getReg .x9 = BitVec.ofNat 64 who15 ∧
         t.getReg .x18 = s.getReg .x18 ∧
         t.getReg .x19 = BitVec.ofNat 64 (who + 1) ∧
         RegsPreserved tmClob s t ∧
         InChain res.1 ∧
         RcurSlotAt t who res.1 ∧
         (if who = who15 then
            ∃ nL n1 n0, res.2 = some (nL, n1, n0) ∧
              InStep1 nL ∧ InChain n1 ∧ InChain n0 ∧
              NarrSlotAt t 4 nL ∧ NarrSlotAt t 5 n1 ∧ NarrSlotAt t 6 n0
          else
            res.2 = none) ∧
         MemEqOutside
           (if who = who15 then
              [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600), (0x1800, 0x1820),
               (0x2080, 0x20E0), (0x8000 + 32 * who, 0x8000 + 32 * who + 32),
               (spT.toNat - 48, spT.toNat)]
            else
              [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600), (0x1800, 0x1820),
               (0x8000 + 32 * who, 0x8000 + 32 * who + 32)]) s t) ∧
        c.steps ≤ 3701 ∧ c.cycles ≤ 3923 + 95 * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 95 ∧ c.calls = 95) := by
  rw [ftsTermOwnerM_eq_flat]
  have hsubI : ∀ r, r ∈ tmLeafClob → r ∈ tmPairClob := by unfold tmLeafClob tmPairClob tmJ1InnerClob tmInnerClob; decide
  have hsubP : ∀ r, r ∈ tmPairClob → r ∈ tmClob := by unfold tmPairClob tmClob; decide
  have hsub0 : CodeAt signImage 0x1b7c#64 tmBlkInit4 := tm_code_sub (lo := 0) (len := 1) (by decide)
  have hst0 : Steps signImage s 1 1 (tmSymInit4.res.st.toState s (tmSymInit4.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound tmSymInit4 hsub0 s hpc trivial) rfl rfl
  set u0 := tmSymInit4.res.st.toState s (tmSymInit4.res.pc.eval s) with hu0
  have hu0pc : u0.pc = 0x1b80#64 := by simp only [hu0, SymState.toState_pc, tmSymInit4.res, E.eval]
  have hregs00 : RegsPreserved tmLeafClob s u0 := SymState.regsPreserved tmPresInit4 s _
  have hmem00 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil tmNilInit4 s _
  have hsk0 : SkSeedAt u0 skSeed := skSeedAt_of_frame hsk (show MemEqOutside [] s u0 from fun a _ => hmem00 a) (by rintro _ ⟨⟩) (by rintro _ ⟨⟩)
  have hp0 := tmLeafPair_spec skSeed pos who15 x15 who 0 cw hpos hx hwho15 hwho (by decide) hcw0 hcw1 hcw2
    spT hspLo hspHi hspAl u0 hu0pc ((hregs00 .x2 (by unfold tmLeafClob tmInnerClob; decide)).trans hsp)
    ((hregs00 .x4 (by unfold tmLeafClob tmInnerClob; decide)).trans hx4)
    ((hregs00 .x8 (by unfold tmLeafClob tmInnerClob; decide)).trans hx8)
    ((hregs00 .x9 (by unfold tmLeafClob tmInnerClob; decide)).trans hx9)
    ((hregs00 .x18 (by unfold tmLeafClob tmInnerClob; decide)).trans hx18)
    ((hregs00 .x19 (by unfold tmLeafClob tmInnerClob; decide)).trans hx19)
    (by simp only [hu0, SymState.toState_getReg, tmSymInit4.res, RegFile.get, E.eval]) hsk0
  have heq0 : (if (if who = who15 then some x15 else none) = some 0 then some (cw 2) else none) =
      (if who = who15 ∧ 0 = x15 then some (cw 2) else none) := by
    by_cases hw : who = who15 <;> simp [hw, eq_comm]
  have heq1 : (if (if who = who15 then some x15 else none) = some 1 then some (cw 2) else none) =
      (if who = who15 ∧ 1 = x15 then some (cw 2) else none) := by
    by_cases hw : who = who15 <;> simp [hw, eq_comm]
  have hL0 := hp0
  rw [← heq0, ← heq1] at hL0
  have hPair1 := simRun_bind_cost hL0 (m₂ := 912) (y₂ := 978 + 25 * ORACLE_QUERY_RISCV_CYCLES) (b₂ := 25) (k₂ := 25)
    (Q := fun u2 (pr : ((Node × Node) × (Node × Node)) × Option Node) =>
      u2.pc = 0x1cf0#64 ∧ u2.getReg .x2 = spT ∧ u2.getReg .x4 = BitVec.ofNat 64 pos ∧
      u2.getReg .x8 = BitVec.ofNat 64 x15 ∧ u2.getReg .x9 = BitVec.ofNat 64 who15 ∧
      u2.getReg .x18 = s.getReg .x18 ∧ u2.getReg .x19 = BitVec.ofNat 64 who ∧
      InChain pr.1.1.1 ∧ InChain pr.1.1.2 ∧ InChain pr.1.2.1 ∧ InChain pr.1.2.2 ∧
      EbufSlotAt u2 0 pr.1.1.1 ∧ EbufSlotAt u2 1 pr.1.1.2 ∧
      EbufSlotAt u2 2 pr.1.2.1 ∧ EbufSlotAt u2 3 pr.1.2.2 ∧
      (if who = who15 then ∃ nL, pr.2 = some nL ∧ InStep1 nL ∧ NarrSlotAt u2 4 nL else pr.2 = none) ∧
      RegsPreserved tmLeafClob s u2 ∧
      MemEqOutside
        (if who = who15 then
           [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600), (0x1800, 0x1820),
            (0x2080, 0x20A0), (spT.toNat - 48, spT.toNat)]
         else
           [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600), (0x1800, 0x1820)]) s u2)
    (fun u1 pr0 ⟨hu1pc, hu1sp, hu1_4, hu1_8, hu1_9, hu1_18, hu1_19, hu1_20, hregs01,
        he0Ch, he1Ch, he0, he1, hsvL0, hmem01⟩ => by
      simp only [show (0 + 1 < 2) = True from eq_true (by decide), ↓reduceIte] at hu1pc
      have hsk1 : SkSeedAt u1 skSeed := by
        by_cases h0 : who = who15 ∧ x15 / 2 = 0
        · simp only [h0, ↓reduceIte] at hmem01
          exact skSeedAt_of_frame hsk0 hmem01
            (fun rng hr => by
              rcases List.mem_cons.mp hr with rfl | h1; left; decide
              rcases List.mem_cons.mp h1 with rfl | h2; left; decide
              rcases List.mem_cons.mp h2 with rfl | h3; left; decide
              rcases List.mem_cons.mp h3 with rfl | h4; left; decide
              rcases List.mem_cons.mp h4 with rfl | h5; left; decide
              rcases List.mem_cons.mp h5 with rfl | h6; left; decide
              simp at h6; subst h6; left; omega)
            (fun rng hr => by
              rcases List.mem_cons.mp hr with rfl | h1; left; decide
              rcases List.mem_cons.mp h1 with rfl | h2; left; decide
              rcases List.mem_cons.mp h2 with rfl | h3; left; decide
              rcases List.mem_cons.mp h3 with rfl | h4; left; decide
              rcases List.mem_cons.mp h4 with rfl | h5; left; decide
              rcases List.mem_cons.mp h5 with rfl | h6; left; decide
              simp at h6; subst h6; left; omega)
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hmem01
          exact skSeedAt_of_frame hsk0 hmem01
            (fun rng hr => by
              rcases List.mem_cons.mp hr with rfl | h1; left; decide
              rcases List.mem_cons.mp h1 with rfl | h2; left; decide
              rcases List.mem_cons.mp h2 with rfl | h3; left; decide
              rcases List.mem_cons.mp h3 with rfl | h4; left; decide
              simp at h4; subst h4; left; decide)
            (fun rng hr => by
              rcases List.mem_cons.mp hr with rfl | h1; left; decide
              rcases List.mem_cons.mp h1 with rfl | h2; left; decide
              rcases List.mem_cons.mp h2 with rfl | h3; left; decide
              rcases List.mem_cons.mp h3 with rfl | h4; left; decide
              simp at h4; subst h4; left; decide)
      have hp1 := tmLeafPair_spec skSeed pos who15 x15 who 1 cw hpos hx hwho15 hwho (by decide) hcw0 hcw1 hcw2
        spT hspLo hspHi hspAl u1 hu1pc hu1sp hu1_4 hu1_8 hu1_9 (hu1_18.trans ((hregs00 .x18 (by unfold tmLeafClob tmInnerClob; decide)).trans hx18))
        hu1_19 hu1_20 hsk1
      have heq2 : (if (if who = who15 then some x15 else none) = some 2 then some (cw 2) else none) =
          (if who = who15 ∧ 2 = x15 then some (cw 2) else none) := by
        by_cases hw : who = who15 <;> simp [hw, eq_comm]
      have heq3 : (if (if who = who15 then some x15 else none) = some 3 then some (cw 2) else none) =
          (if who = who15 ∧ 3 = x15 then some (cw 2) else none) := by
        by_cases hw : who = who15 <;> simp [hw, eq_comm]
      have hL1 := hp1
      rw [← heq2, ← heq3] at hL1
      refine simRun_map_cost (f := fun pr1 => ((pr0.1, pr1.1), pr0.2.or pr1.2)) hL1 ?_
      exact fun u2 pr1 ⟨hu2pc, hu2sp, hu2_4, hu2_8, hu2_9, hu2_18, hu2_19, _, hregs12,
          he2Ch, he3Ch, he2, he3, hsvL1, hmem12⟩ => by
          simp only [show (1 + 1 < 2) = False from eq_false (by decide), ↓reduceIte] at hu2pc
          have hdisjE : ∀ k, k < 2 → ∀ rng ∈ ([(0x1000, 0x1040), (0x1200, 0x1220),
              (0x1400 + 32 * 2, 0x1400 + 32 * 2 + 32), (0x1400 + 32 * 3, 0x1400 + 32 * 3 + 32),
              (0x1800, 0x1820), (0x2080, 0x20A0), (spT.toNat - 48, spT.toNat)] : List (Nat × Nat)),
              0x1400 + 32 * k + 32 ≤ rng.1 ∨ rng.2 ≤ 0x1400 + 32 * k := by
            intro k hk rng hr
            rcases List.mem_cons.mp hr with rfl | h1; right; omega
            rcases List.mem_cons.mp h1 with rfl | h2; right; omega
            rcases List.mem_cons.mp h2 with rfl | h3; left; omega
            rcases List.mem_cons.mp h3 with rfl | h4; left; omega
            rcases List.mem_cons.mp h4 with rfl | h5; left; omega
            rcases List.mem_cons.mp h5 with rfl | h6; left; omega
            rcases List.mem_singleton.mp h6 with rfl; left; omega
          have he0' : EbufSlotAt u2 0 pr0.1.1 := by
            by_cases h1 : who = who15 ∧ x15 / 2 = 1
            · simp only [eq_true h1, ↓reduceIte] at hmem12
              exact ebufSlotAt_of_frame he0 hmem12 (fun rng hr => hdisjE 0 (by decide) rng
                (by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)) (by decide)
            · simp only [eq_false h1, ↓reduceIte] at hmem12
              exact ebufSlotAt_of_frame he0 hmem12 (fun rng hr => hdisjE 0 (by decide) rng
                (by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp)) (by decide)
          have he1' : EbufSlotAt u2 1 pr0.1.2 := by
            by_cases h1 : who = who15 ∧ x15 / 2 = 1
            · simp only [eq_true h1, ↓reduceIte] at hmem12
              exact ebufSlotAt_of_frame he1 hmem12 (fun rng hr => hdisjE 1 (by decide) rng
                (by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)) (by decide)
            · simp only [eq_false h1, ↓reduceIte] at hmem12
              exact ebufSlotAt_of_frame he1 hmem12 (fun rng hr => hdisjE 1 (by decide) rng
                (by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp)) (by decide)
          refine ⟨hu2pc, hu2sp, hu2_4, hu2_8, hu2_9, hu2_18.trans (hu1_18.trans (hregs00 .x18 (by unfold tmLeafClob tmInnerClob; decide))),
            hu2_19, he0Ch, he1Ch, he2Ch, he3Ch, he0', he1', he2, he3, ?_,
            (hregs00.trans hregs01 (fun _ h => h) (fun _ h => h)).trans hregs12 (fun _ h => h) (fun _ h => h), ?_⟩
          · by_cases hw : who = who15
            · simp only [eq_true hw, ↓reduceIte]
              by_cases h0 : x15 / 2 = 0
              · have h0' : who = who15 ∧ x15 / 2 = 0 := ⟨hw, h0⟩
                have h1' : ¬ (who = who15 ∧ x15 / 2 = 1) := by omega
                simp only [eq_true h0', ↓reduceIte] at hsvL0; obtain ⟨nL, hpr02, hnL, hns⟩ := hsvL0
                simp only [eq_false h1', ↓reduceIte] at hsvL1 hmem12
                refine ⟨nL, by simp [hpr02, Option.or], hnL, ?_⟩
                exact narrSlotAt_of_frame hns hmem12 (fun rng hr => by
                  rcases List.mem_cons.mp hr with rfl | h1; right; decide
                  rcases List.mem_cons.mp h1 with rfl | h2; right; decide
                  rcases List.mem_cons.mp h2 with rfl | h3; right; decide
                  rcases List.mem_cons.mp h3 with rfl | h4; right; decide
                  rcases List.mem_singleton.mp h4 with rfl; right; decide) (by decide)
              · have h1' : who = who15 ∧ x15 / 2 = 1 := ⟨hw, by omega⟩
                have h0' : ¬ (who = who15 ∧ x15 / 2 = 0) := by omega
                simp only [eq_false h0', ↓reduceIte] at hsvL0
                simp only [eq_true h1', ↓reduceIte] at hsvL1; obtain ⟨nL, hpr12, hnL, hns⟩ := hsvL1
                exact ⟨nL, by simp [hsvL0, hpr12, Option.or], hnL, hns⟩
            · simp [hw] at hsvL0 hsvL1 ⊢; simp [hsvL0, hsvL1, Option.or]
          · have hm12_coarse : MemEqOutside
                (if who = who15 then [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600),
                    (0x1800, 0x1820), (0x2080, 0x20A0), (spT.toNat - 48, spT.toNat)]
                 else [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600), (0x1800, 0x1820)]) u1 u2 := by
              by_cases h1 : who = who15 ∧ x15 / 2 = 1
              · simp only [eq_true h1, ↓reduceIte] at hmem12
                have hw : who = who15 := h1.1
                simp only [eq_true hw, ↓reduceIte]
                exact MemEqOutside.mono hmem12 fun rng hr => by
                  rcases List.mem_cons.mp hr with rfl | ha; exact ⟨_, List.mem_cons_self, by omega, by omega⟩
                  rcases List.mem_cons.mp ha with rfl | hb; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
                  rcases List.mem_cons.mp hb with rfl | hc; exact ⟨(0x1400, 0x1600), by simp, by omega, by omega⟩
                  rcases List.mem_cons.mp hc with rfl | hd; exact ⟨(0x1400, 0x1600), by simp, by omega, by omega⟩
                  rcases List.mem_cons.mp hd with rfl | he; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
                  rcases List.mem_cons.mp he with rfl | hf; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
                  rcases List.mem_singleton.mp hf with rfl; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
              · simp only [eq_false h1, ↓reduceIte] at hmem12
                by_cases hw : who = who15
                · simp only [eq_true hw, ↓reduceIte]
                  exact MemEqOutside.mono hmem12 fun rng hr => by
                    rcases List.mem_cons.mp hr with rfl | ha; exact ⟨_, List.mem_cons_self, by omega, by omega⟩
                    rcases List.mem_cons.mp ha with rfl | hb; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
                    rcases List.mem_cons.mp hb with rfl | hc; exact ⟨(0x1400, 0x1600), by simp, by omega, by omega⟩
                    rcases List.mem_cons.mp hc with rfl | hd; exact ⟨(0x1400, 0x1600), by simp, by omega, by omega⟩
                    rcases List.mem_singleton.mp hd with rfl; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
                · simp only [eq_false hw, ↓reduceIte]
                  exact MemEqOutside.mono hmem12 fun rng hr => by
                    rcases List.mem_cons.mp hr with rfl | ha; exact ⟨_, List.mem_cons_self, by omega, by omega⟩
                    rcases List.mem_cons.mp ha with rfl | hb; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
                    rcases List.mem_cons.mp hb with rfl | hc; exact ⟨(0x1400, 0x1600), by simp, by omega, by omega⟩
                    rcases List.mem_cons.mp hc with rfl | hd; exact ⟨(0x1400, 0x1600), by simp, by omega, by omega⟩
                    rcases List.mem_singleton.mp hd with rfl; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
            have hm01_coarse : MemEqOutside
                (if who = who15 then [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600),
                    (0x1800, 0x1820), (0x2080, 0x20A0), (spT.toNat - 48, spT.toNat)]
                 else [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600), (0x1800, 0x1820)]) s u1 := by
              by_cases h0 : who = who15 ∧ x15 / 2 = 0
              · simp only [eq_true h0, ↓reduceIte] at hmem01
                have hw : who = who15 := h0.1
                simp only [eq_true hw, ↓reduceIte]
                exact fun a ha => (hmem01 a (fun rng hr => by
                  rcases List.mem_cons.mp hr with rfl | ha'; exact ha _ (by simp)
                  rcases List.mem_cons.mp ha' with rfl | hb'; exact ha _ (by simp)
                  rcases List.mem_cons.mp hb' with rfl | hc'; rcases ha (0x1400, 0x1600) (by simp) with hlt | hle <;> [left; right] <;> omega
                  rcases List.mem_cons.mp hc' with rfl | hd'; rcases ha (0x1400, 0x1600) (by simp) with hlt | hle <;> [left; right] <;> omega
                  rcases List.mem_cons.mp hd' with rfl | he'; exact ha _ (by simp)
                  rcases List.mem_cons.mp he' with rfl | hf'; exact ha _ (by simp)
                  rcases List.mem_singleton.mp hf' with rfl; exact ha _ (by simp))).trans (hmem00 a)
              · simp only [eq_false h0, ↓reduceIte] at hmem01
                by_cases hw : who = who15
                · simp only [eq_true hw, ↓reduceIte]
                  exact fun a ha => (hmem01 a (fun rng hr => by
                    rcases List.mem_cons.mp hr with rfl | ha'; exact ha _ (by simp)
                    rcases List.mem_cons.mp ha' with rfl | hb'; exact ha _ (by simp)
                    rcases List.mem_cons.mp hb' with rfl | hc'; rcases ha (0x1400, 0x1600) (by simp) with hlt | hle <;> [left; right] <;> omega
                    rcases List.mem_cons.mp hc' with rfl | hd'; rcases ha (0x1400, 0x1600) (by simp) with hlt | hle <;> [left; right] <;> omega
                    rcases List.mem_singleton.mp hd' with rfl; exact ha _ (by simp))).trans (hmem00 a)
                · simp only [eq_false hw, ↓reduceIte]
                  exact fun a ha => (hmem01 a (fun rng hr => by
                    rcases List.mem_cons.mp hr with rfl | ha'; exact ha _ (by simp)
                    rcases List.mem_cons.mp ha' with rfl | hb'; exact ha _ (by simp)
                    rcases List.mem_cons.mp hb' with rfl | hc'; rcases ha (0x1400, 0x1600) (by simp) with hlt | hle <;> [left; right] <;> omega
                    rcases List.mem_cons.mp hc' with rfl | hd'; rcases ha (0x1400, 0x1600) (by simp) with hlt | hle <;> [left; right] <;> omega
                    rcases List.mem_singleton.mp hd' with rfl; exact ha _ (by simp))).trans (hmem00 a)
            exact fun a ha => (hm12_coarse a ha).trans (hm01_coarse a ha))
  have hStepLeaves := simRun_steps_then_cost hst0 hPair1
  have hPairJ1 := simRun_bind_cost hStepLeaves
    (ideal₂ := fun pr => do
      let r0 ← ftsMergePairM pos S_TERM 1 who 0 CAPS_TERM_1 false
        (if who = who15 then some (x15 ^^^ 1, cw 1) else none) pr.1.1.1 pr.1.1.2
      let r1 ← ftsMergePairM pos S_TERM 1 who 1 CAPS_TERM_1 false
        (if who = who15 then some (x15 ^^^ 1, cw 1) else none) pr.1.2.1 pr.1.2.2
      pure ((r0.1, r1.1), match pr.2, r0.2.or r1.2 with
        | some nL, some n1 => some (nL, n1)
        | _, _ => none))
    (m₂ := 1 + 630 + 630)
    (y₂ := 1 + (660 + 15 * ORACLE_QUERY_RISCV_CYCLES) + (660 + 15 * ORACLE_QUERY_RISCV_CYCLES))
    (b₂ := 30) (k₂ := 30)
    (Q := fun u7 (out : (Node × Node) × Option (Node × Node)) =>
      u7.pc = 0x1e40#64 ∧ u7.getReg .x2 = spT ∧ u7.getReg .x4 = BitVec.ofNat 64 pos ∧
      u7.getReg .x8 = BitVec.ofNat 64 x15 ∧ u7.getReg .x9 = BitVec.ofNat 64 who15 ∧
      u7.getReg .x18 = s.getReg .x18 ∧ u7.getReg .x19 = BitVec.ofNat 64 who ∧
      InChain out.1.1 ∧ InChain out.1.2 ∧
      EbufSlotAt u7 4 out.1.1 ∧ EbufSlotAt u7 5 out.1.2 ∧
      (if who = who15 then
         ∃ nL n1, out.2 = some (nL, n1) ∧ InStep1 nL ∧ InChain n1 ∧ NarrSlotAt u7 4 nL ∧ NarrSlotAt u7 5 n1
       else out.2 = none) ∧
      RegsPreserved tmPairClob s u7 ∧
      MemEqOutside
        (if who = who15 then
           [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600), (0x1800, 0x1820),
            (0x2080, 0x20C0), (spT.toNat - 48, spT.toNat)]
         else [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600), (0x1800, 0x1820)]) s u7)
    (fun u2 pr ⟨hu2pc, hu2sp, hu2_4, hu2_8, hu2_9, hu2_18, hu2_19,
        he0Ch, he1Ch, he2Ch, he3Ch, he0, he1, he2, he3, hsvL, hregs02, hmem02⟩ => by
      have hsubI4 : CodeAt signImage 0x1cf0#64 tmBlkInit4_1 := tm_code_sub (lo := 93) (len := 1) (by decide)
      have hstI4 : Steps signImage u2 1 1 (tmSymInit4_1.res.st.toState u2 (tmSymInit4_1.res.pc.eval u2)) :=
        Steps.of_eq (symRun_sound tmSymInit4_1 hsubI4 u2 hu2pc trivial) rfl rfl
      set u3 := tmSymInit4_1.res.st.toState u2 (tmSymInit4_1.res.pc.eval u2) with hu3
      have hu3pc : u3.pc = 0x1cf4#64 := by simp only [hu3, SymState.toState_pc, tmSymInit4_1.res, E.eval]
      have hregs23 : RegsPreserved tmLeafClob u2 u3 := SymState.regsPreserved tmPresInit4_1 u2 _
      have hmem23 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil tmNilInit4_1 u2 _
      have hj0 := tmJ1Pair_spec pos who15 x15 who 0 cw pr.1.1.1 pr.1.1.2 hpos hx hwho15 hwho (by decide)
        hcw0 hcw1 hcw2 he0Ch he1Ch spT hspLo hspHi hspAl u3 hu3pc
        ((hregs23 .x2 (by unfold tmLeafClob tmInnerClob; decide)).trans hu2sp)
        ((hregs23 .x4 (by unfold tmLeafClob tmInnerClob; decide)).trans hu2_4)
        ((hregs23 .x8 (by unfold tmLeafClob tmInnerClob; decide)).trans hu2_8)
        ((hregs23 .x9 (by unfold tmLeafClob tmInnerClob; decide)).trans hu2_9)
        ((hregs23 .x18 (by unfold tmLeafClob tmInnerClob; decide)).trans (hu2_18.trans hx18))
        ((hregs23 .x19 (by unfold tmLeafClob tmInnerClob; decide)).trans hu2_19)
        (by simp only [hu3, SymState.toState_getReg, tmSymInit4_1.res, RegFile.get, E.eval])
        (ebufSlotAt_of_frame (rs := []) he0 (fun a _ => hmem23 a) (fun _ h => by cases h) (by decide))
        (ebufSlotAt_of_frame (rs := []) he1 (fun a _ => hmem23 a) (fun _ h => by cases h) (by decide))
      have hj0s := simRun_steps_then_cost hstI4 hj0
      refine (simRun_bind_cost hj0s (m₂ := 630) (y₂ := 660 + 15 * ORACLE_QUERY_RISCV_CYCLES) (b₂ := 15) (k₂ := 15)
        fun u4 ⟨e4, sv1a⟩ ⟨hu4pc, hu4sp, hu4_4, hu4_8, hu4_9, hu4_18, hu4_19, hu4_20, hregs34,
            he4Ch, hebuf4, hsv1a, hmem34⟩ => by
          simp only [show (0 + 1 < 2) = True from eq_true (by decide), ↓reduceIte] at hu4pc
          have hdisjE23 : ∀ k, (k = 2 ∨ k = 3) → ∀ rng ∈ ([(0x1000, 0x1040), (0x1200, 0x1220),
              (0x1400 + 32 * 4, 0x1400 + 32 * 4 + 32), (0x20A0, 0x20C0), (spT.toNat - 48, spT.toNat)] : List (Nat × Nat)),
              0x1400 + 32 * k + 32 ≤ rng.1 ∨ rng.2 ≤ 0x1400 + 32 * k := by
            intro k hk rng hr
            rcases List.mem_cons.mp hr with rfl | h1; right; omega
            rcases List.mem_cons.mp h1 with rfl | h2; right; omega
            rcases List.mem_cons.mp h2 with rfl | h3; left; rcases hk with rfl | rfl <;> omega
            rcases List.mem_cons.mp h3 with rfl | h4; left; rcases hk with rfl | rfl <;> omega
            simp at h4; subst h4; left; rcases hk with rfl | rfl <;> omega
          have he2_4 : EbufSlotAt u4 2 pr.1.2.1 := by
            by_cases h1 : who = who15 ∧ x15 / 2 = 0
            · simp only [h1, ↓reduceIte] at hmem34
              exact ebufSlotAt_of_frame (ebufSlotAt_of_frame (rs := []) he2 (fun a _ => hmem23 a) (fun _ h => by cases h) (by decide))
                hmem34 (fun rng hr => hdisjE23 2 (Or.inl rfl) rng (by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp)) (by decide)
            · simp only [h1, ↓reduceIte] at hmem34
              exact ebufSlotAt_of_frame (ebufSlotAt_of_frame (rs := []) he2 (fun a _ => hmem23 a) (fun _ h => by cases h) (by decide))
                hmem34 (fun rng hr => hdisjE23 2 (Or.inl rfl) rng (by simp at hr; rcases hr with rfl | rfl | rfl <;> simp)) (by decide)
          have he3_4 : EbufSlotAt u4 3 pr.1.2.2 := by
            by_cases h1 : who = who15 ∧ x15 / 2 = 0
            · simp only [h1, ↓reduceIte] at hmem34
              exact ebufSlotAt_of_frame (ebufSlotAt_of_frame (rs := []) he3 (fun a _ => hmem23 a) (fun _ h => by cases h) (by decide))
                hmem34 (fun rng hr => hdisjE23 3 (Or.inr rfl) rng (by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp)) (by decide)
            · simp only [h1, ↓reduceIte] at hmem34
              exact ebufSlotAt_of_frame (ebufSlotAt_of_frame (rs := []) he3 (fun a _ => hmem23 a) (fun _ h => by cases h) (by decide))
                hmem34 (fun rng hr => hdisjE23 3 (Or.inr rfl) rng (by simp at hr; rcases hr with rfl | rfl | rfl <;> simp)) (by decide)
          have hj1 := tmJ1Pair_spec pos who15 x15 who 1 cw pr.1.2.1 pr.1.2.2 hpos hx hwho15 hwho (by decide)
            hcw0 hcw1 hcw2 he2Ch he3Ch spT hspLo hspHi hspAl u4 hu4pc hu4sp hu4_4 hu4_8 hu4_9
            (hu4_18.trans ((hregs23 .x18 (by unfold tmLeafClob tmInnerClob; decide)).trans (hu2_18.trans hx18)))
            hu4_19 hu4_20 he2_4 he3_4
          refine simRun_map_cost (f := fun r => ((e4, r.1), match pr.2, sv1a.or r.2 with | some nL, some n1 => some (nL, n1) | _, _ => none)) hj1 ?_
          exact fun u5 ⟨e5, sv1b⟩ ⟨hu5pc, hu5sp, hu5_4, hu5_8, hu5_9, hu5_18, hu5_19, _, hregs45,
              he5Ch, hebuf5, hsv1b, hmem45⟩ => by
              simp only [show (1 + 1 < 2) = False from eq_false (by decide), ↓reduceIte] at hu5pc
              have hregs05 : RegsPreserved tmPairClob s u5 :=
                ((hregs02.trans hregs23 (fun _ h => h) (fun _ h => h)).trans hregs34 hsubI (fun _ h => h)).trans
                  hregs45 (fun _ h => h) (fun _ h => h)
              have hebuf4_5 : EbufSlotAt u5 4 e4 := by
                have hno : ∀ rng ∈ ([(0x1000, 0x1040), (0x1200, 0x1220),
                    (0x1400 + 32 * 5, 0x1400 + 32 * 5 + 32), (0x20A0, 0x20C0), (spT.toNat - 48, spT.toNat)] : List (Nat × Nat)),
                    0x1400 + 32 * 4 + 32 ≤ rng.1 ∨ rng.2 ≤ 0x1400 + 32 * 4 := by
                  intro rng hr; rcases List.mem_cons.mp hr with rfl | h1; right; omega
                  rcases List.mem_cons.mp h1 with rfl | h2; right; omega
                  rcases List.mem_cons.mp h2 with rfl | h3; left; omega
                  rcases List.mem_cons.mp h3 with rfl | h4; left; omega
                  rcases List.mem_singleton.mp h4 with rfl; left; omega
                by_cases h1 : who = who15 ∧ x15 / 2 = 1
                · simp only [eq_true h1, ↓reduceIte] at hmem45
                  exact ebufSlotAt_of_frame hebuf4 hmem45 (fun rng hr => hno rng (by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp)) (by decide)
                · simp only [eq_false h1, ↓reduceIte] at hmem45
                  exact ebufSlotAt_of_frame hebuf4 hmem45 (fun rng hr => hno rng (by simp at hr; rcases hr with rfl | rfl | rfl <;> simp)) (by decide)
              refine ⟨hu5pc, hu5sp, hu5_4, hu5_8, hu5_9,
                hu5_18.trans (hu4_18.trans ((hregs23 .x18 (by unfold tmLeafClob tmInnerClob; decide)).trans hu2_18)),
                hu5_19, he4Ch, he5Ch, hebuf4_5, hebuf5, ?_, hregs05, ?_⟩
              · by_cases hw : who = who15
                · simp only [eq_true hw, ↓reduceIte] at hsvL ⊢; obtain ⟨nL, hpr2, hnL, hnsL⟩ := hsvL
                  have hnsL5 : NarrSlotAt u5 4 nL := by
                    have hno34 : ∀ rng ∈ ([(0x1000, 0x1040), (0x1200, 0x1220), (0x1400 + 32 * 4, 0x1400 + 32 * 4 + 32),
                        (0x20A0, 0x20C0), (spT.toNat - 48, spT.toNat)] : List (Nat × Nat)),
                        0x2080 + 32 ≤ rng.1 ∨ rng.2 ≤ 0x2080 := by
                      intro rng hr; rcases List.mem_cons.mp hr with rfl | h1; right; decide
                      rcases List.mem_cons.mp h1 with rfl | h2; right; decide
                      rcases List.mem_cons.mp h2 with rfl | h3; right; omega
                      rcases List.mem_cons.mp h3 with rfl | h4; left; decide
                      rcases List.mem_singleton.mp h4 with rfl; left; omega
                    have hno45 : ∀ rng ∈ ([(0x1000, 0x1040), (0x1200, 0x1220), (0x1400 + 32 * 5, 0x1400 + 32 * 5 + 32),
                        (0x20A0, 0x20C0), (spT.toNat - 48, spT.toNat)] : List (Nat × Nat)),
                        0x2080 + 32 ≤ rng.1 ∨ rng.2 ≤ 0x2080 := by
                      intro rng hr; rcases List.mem_cons.mp hr with rfl | h1; right; decide
                      rcases List.mem_cons.mp h1 with rfl | h2; right; decide
                      rcases List.mem_cons.mp h2 with rfl | h3; right; omega
                      rcases List.mem_cons.mp h3 with rfl | h4; left; decide
                      rcases List.mem_singleton.mp h4 with rfl; left; omega
                    have hns4 : NarrSlotAt u4 4 nL := by
                      by_cases h0 : who = who15 ∧ x15 / 2 = 0
                      · simp only [eq_true h0, ↓reduceIte] at hmem34
                        exact narrSlotAt_of_frame (narrSlotAt_of_frame (rs := []) hnsL (fun a _ => hmem23 a) (fun _ h => by cases h) (by decide))
                          hmem34 (fun rng hr => hno34 rng (by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp)) (by decide)
                      · simp only [eq_false h0, ↓reduceIte] at hmem34
                        exact narrSlotAt_of_frame (narrSlotAt_of_frame (rs := []) hnsL (fun a _ => hmem23 a) (fun _ h => by cases h) (by decide))
                          hmem34 (fun rng hr => hno34 rng (by simp at hr; rcases hr with rfl | rfl | rfl <;> simp)) (by decide)
                    by_cases h1 : who = who15 ∧ x15 / 2 = 1
                    · simp only [eq_true h1, ↓reduceIte] at hmem45
                      exact narrSlotAt_of_frame hns4 hmem45 (fun rng hr => hno45 rng (by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp)) (by decide)
                    · simp only [eq_false h1, ↓reduceIte] at hmem45
                      exact narrSlotAt_of_frame hns4 hmem45 (fun rng hr => hno45 rng (by simp at hr; rcases hr with rfl | rfl | rfl <;> simp)) (by decide)
                  by_cases h0 : x15 / 2 = 0
                  · have h0' : who = who15 ∧ x15 / 2 = 0 := ⟨hw, h0⟩
                    have h1' : ¬ (who = who15 ∧ x15 / 2 = 1) := by omega
                    simp only [eq_true h0', ↓reduceIte] at hsv1a; obtain ⟨n1, hsv1a', hn1, hns1⟩ := hsv1a
                    simp only [eq_false h1', ↓reduceIte] at hsv1b hmem45
                    refine ⟨nL, n1, by simp [hpr2, hsv1a', Option.or], hnL, hn1, hnsL5, ?_⟩
                    exact narrSlotAt_of_frame hns1 hmem45 (fun rng hr => by
                      rcases List.mem_cons.mp hr with rfl | ha; right; decide
                      rcases List.mem_cons.mp ha with rfl | hb; right; decide
                      rcases List.mem_singleton.mp hb with rfl; right; omega) (by decide)
                  · have h1' : who = who15 ∧ x15 / 2 = 1 := ⟨hw, by omega⟩
                    have h0' : ¬ (who = who15 ∧ x15 / 2 = 0) := by omega
                    simp only [eq_false h0', ↓reduceIte] at hsv1a
                    simp only [eq_true h1', ↓reduceIte] at hsv1b; obtain ⟨n1, hsv1b', hn1, hns1⟩ := hsv1b
                    exact ⟨nL, n1, by simp [hpr2, hsv1a, hsv1b', Option.or], hnL, hn1, hnsL5, hns1⟩
                · simp [hw] at hsvL hsv1a hsv1b ⊢; simp [hsvL, hsv1a, hsv1b]
              · by_cases hw : who = who15
                · simp only [eq_true hw, ↓reduceIte] at hmem02 ⊢
                  have hmono34 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600),
                      (0x1800, 0x1820), (0x2080, 0x20C0), (spT.toNat - 48, spT.toNat)] u3 u4 := by
                    by_cases h0 : who = who15 ∧ x15 / 2 = 0
                    · simp only [eq_true h0, ↓reduceIte] at hmem34
                      exact MemEqOutside.mono hmem34 fun r hr => by
                        rcases List.mem_cons.mp hr with rfl | ha; exact ⟨_, List.mem_cons_self, by omega, by omega⟩
                        rcases List.mem_cons.mp ha with rfl | hb; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
                        rcases List.mem_cons.mp hb with rfl | hc; exact ⟨(0x1400, 0x1600), by simp, by omega, by omega⟩
                        rcases List.mem_cons.mp hc with rfl | hd; exact ⟨(0x2080, 0x20C0), by simp, by omega, by omega⟩
                        rcases List.mem_singleton.mp hd with rfl; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
                    · simp only [eq_false h0, ↓reduceIte] at hmem34
                      exact MemEqOutside.mono hmem34 fun r hr => by
                        rcases List.mem_cons.mp hr with rfl | ha; exact ⟨_, List.mem_cons_self, by omega, by omega⟩
                        rcases List.mem_cons.mp ha with rfl | hb; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
                        rcases List.mem_singleton.mp hb with rfl; exact ⟨(0x1400, 0x1600), by simp, by omega, by omega⟩
                  have hmono45 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600),
                      (0x1800, 0x1820), (0x2080, 0x20C0), (spT.toNat - 48, spT.toNat)] u4 u5 := by
                    by_cases h1 : who = who15 ∧ x15 / 2 = 1
                    · simp only [eq_true h1, ↓reduceIte] at hmem45
                      exact MemEqOutside.mono hmem45 fun r hr => by
                        rcases List.mem_cons.mp hr with rfl | ha; exact ⟨_, List.mem_cons_self, by omega, by omega⟩
                        rcases List.mem_cons.mp ha with rfl | hb; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
                        rcases List.mem_cons.mp hb with rfl | hc; exact ⟨(0x1400, 0x1600), by simp, by omega, by omega⟩
                        rcases List.mem_cons.mp hc with rfl | hd; exact ⟨(0x2080, 0x20C0), by simp, by omega, by omega⟩
                        rcases List.mem_singleton.mp hd with rfl; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
                    · simp only [eq_false h1, ↓reduceIte] at hmem45
                      exact MemEqOutside.mono hmem45 fun r hr => by
                        rcases List.mem_cons.mp hr with rfl | ha; exact ⟨_, List.mem_cons_self, by omega, by omega⟩
                        rcases List.mem_cons.mp ha with rfl | hb; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
                        rcases List.mem_singleton.mp hb with rfl; exact ⟨(0x1400, 0x1600), by simp, by omega, by omega⟩
                  exact fun a ha => (hmono45 a ha).trans ((hmono34 a ha).trans ((hmem23 a).trans
                    (hmem02 a (fun r hr => by
                      rcases List.mem_cons.mp hr with rfl | ha'; exact ha _ (by simp)
                      rcases List.mem_cons.mp ha' with rfl | hb'; exact ha _ (by simp)
                      rcases List.mem_cons.mp hb' with rfl | hc'; exact ha _ (by simp)
                      rcases List.mem_cons.mp hc' with rfl | hd'; exact ha _ (by simp)
                      rcases List.mem_cons.mp hd' with rfl | he'; rcases ha (0x2080, 0x20C0) (by simp) with hlt | hle <;> [left; right] <;> omega
                      rcases List.mem_singleton.mp he' with rfl; exact ha _ (by simp)))))
                · simp only [hw, false_and, ↓reduceIte] at hmem34 hmem45 hmem02 ⊢
                  exact fun a ha => (hmem45 a (fun r hr => by
                    rcases List.mem_cons.mp hr with rfl | ha'; exact ha _ (by simp)
                    rcases List.mem_cons.mp ha' with rfl | hb'; exact ha _ (by simp)
                    rcases List.mem_singleton.mp hb' with rfl; rcases ha (0x1400, 0x1600) (by simp) with hlt | hle <;> [left; right] <;> omega)).trans
                    ((hmem34 a (fun r hr => by
                      rcases List.mem_cons.mp hr with rfl | ha'; exact ha _ (by simp)
                      rcases List.mem_cons.mp ha' with rfl | hb'; exact ha _ (by simp)
                      rcases List.mem_singleton.mp hb' with rfl; rcases ha (0x1400, 0x1600) (by simp) with hlt | hle <;> [left; right] <;> omega)).trans
                      ((hmem23 a).trans (hmem02 a ha)))).conseq
        (le_refl _) fun u5 res c ⟨hp, hst, hcyc, hblk, hcal⟩ _ => ⟨hp, by omega, by omega, by omega, by omega⟩)
  have hOwnerRes := simRun_bind_cost hPairJ1
    (ideal₂ := fun out => do
      let r ← ftsMergePairM pos S_TERM 0 who 0 CAPS_TERM_0 false
        (if who = who15 then some (x15 / 2 ^^^ 1, cw 0) else none) out.1.1 out.1.2
      pure (r.1, match out.2, r.2 with | some (nL, n1), some n0 => some (nL, n1, n0) | _, _ => none))
    (m₂ := 615) (y₂ := 645 + 15 * ORACLE_QUERY_RISCV_CYCLES) (b₂ := 15) (k₂ := 15)
    (Q := fun t res =>
      t.pc = (if who + 1 < 512 then 0x1b7c#64 else 0x1f50#64) ∧
      t.getReg .x2 = spT ∧
      t.getReg .x4 = BitVec.ofNat 64 pos ∧
      t.getReg .x8 = BitVec.ofNat 64 x15 ∧
      t.getReg .x9 = BitVec.ofNat 64 who15 ∧
      t.getReg .x18 = s.getReg .x18 ∧
      t.getReg .x19 = BitVec.ofNat 64 (who + 1) ∧
      RegsPreserved tmClob s t ∧
      InChain res.1 ∧
      RcurSlotAt t who res.1 ∧
      (if who = who15 then
         ∃ nL n1 n0, res.2 = some (nL, n1, n0) ∧
           InStep1 nL ∧ InChain n1 ∧ InChain n0 ∧
           NarrSlotAt t 4 nL ∧ NarrSlotAt t 5 n1 ∧ NarrSlotAt t 6 n0
       else
         res.2 = none) ∧
      MemEqOutside
        (if who = who15 then
           [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600), (0x1800, 0x1820),
            (0x2080, 0x20E0), (0x8000 + 32 * who, 0x8000 + 32 * who + 32),
            (spT.toNat - 48, spT.toNat)]
         else
           [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600), (0x1800, 0x1820),
            (0x8000 + 32 * who, 0x8000 + 32 * who + 32)]) s t)
    (fun u7 out ⟨hu7pc, hu7sp, hu7_4, hu7_8, hu7_9, hu7_18, hu7_19,
        he4Ch, he5Ch, hebuf4, hebuf5, hsv7, hregs07, hmem07⟩ => by
      have hj0 := tmJ0_spec pos who15 x15 who cw out.1.1 out.1.2 hpos hx hwho15 hwho hcw0 hcw1 hcw2 he4Ch he5Ch
        spT hspLo hspHi hspAl u7 hu7pc hu7sp hu7_4 hu7_8 hu7_9 (hu7_18.trans hx18) hu7_19 hebuf4 hebuf5
      refine simRun_map_cost (f := fun r => (r.1, match out.2, r.2 with | some (nL, n1), some n0 => some (nL, n1, n0) | _, _ => none)) hj0 ?_
      exact
        fun t ⟨root, sv0⟩ ⟨htpc, htsp, ht_4, ht_8, ht_9, ht_18, ht_19, hregs7t, hrtCh, hrcur, hsv0, hmem7t⟩ => by
          refine ⟨htpc, htsp, ht_4, ht_8, ht_9, ht_18.trans hu7_18, ht_19,
            (hregs07.trans hregs7t hsubP (fun _ h => h)), hrtCh, hrcur, ?_, ?_⟩
          · by_cases hw : who = who15
            · simp only [eq_true hw, ↓reduceIte] at hsv7 hsv0 hmem7t ⊢
              obtain ⟨nL, n1, hout2, hnL, hn1, hnsL, hns1⟩ := hsv7
              obtain ⟨n0, hsv0', hn0, hns0⟩ := hsv0
              have hno6 : ∀ rng ∈ ([(0x1000, 0x1040), (0x1200, 0x1220),
                  (0x8000 + 32 * who, 0x8000 + 32 * who + 32), (0x20C0, 0x20E0), (spT.toNat - 48, spT.toNat)] : List (Nat × Nat)),
                  (∀ slot, slot = 4 ∨ slot = 5 → 0x2000 + 32 * slot + 32 ≤ rng.1 ∨ rng.2 ≤ 0x2000 + 32 * slot) := by
                intro rng hr slot hslot
                rcases List.mem_cons.mp hr with rfl | h1; right; rcases hslot with rfl | rfl <;> decide
                rcases List.mem_cons.mp h1 with rfl | h2; right; rcases hslot with rfl | rfl <;> decide
                rcases List.mem_cons.mp h2 with rfl | h3; left; rcases hslot with rfl | rfl <;> omega
                rcases List.mem_cons.mp h3 with rfl | h4; left; rcases hslot with rfl | rfl <;> omega
                rcases List.mem_singleton.mp h4 with rfl; left; rcases hslot with rfl | rfl <;> omega
              refine ⟨nL, n1, n0, by simp [hout2, hsv0'], hnL, hn1, hn0, ?_, ?_, hns0⟩
              · exact narrSlotAt_of_frame hnsL hmem7t (fun rng hr => hno6 rng hr 4 (Or.inl rfl)) (by decide)
              · exact narrSlotAt_of_frame hns1 hmem7t (fun rng hr => hno6 rng hr 5 (Or.inr rfl)) (by decide)
            · simp [hw] at hsv7 hsv0 ⊢; simp [hsv7, hsv0]
          · by_cases hw : who = who15
            · simp only [eq_true hw, ↓reduceIte] at hmem07 hmem7t ⊢
              intro a ha
              rw [hmem7t a (fun r hr => by
                rcases List.mem_cons.mp hr with rfl | ha'; exact ha _ (by simp)
                rcases List.mem_cons.mp ha' with rfl | hb'; exact ha _ (by simp)
                rcases List.mem_cons.mp hb' with rfl | hc'; exact ha _ (by simp)
                rcases List.mem_cons.mp hc' with rfl | hd'; rcases ha (0x2080, 0x20E0) (by simp) with hlt | hle <;> [left; right] <;> omega
                rcases List.mem_singleton.mp hd' with rfl; exact ha _ (by simp)),
                hmem07 a (fun r hr => by
                rcases List.mem_cons.mp hr with rfl | ha'; exact ha _ (by simp)
                rcases List.mem_cons.mp ha' with rfl | hb'; exact ha _ (by simp)
                rcases List.mem_cons.mp hb' with rfl | hc'; exact ha _ (by simp)
                rcases List.mem_cons.mp hc' with rfl | hd'; exact ha _ (by simp)
                rcases List.mem_cons.mp hd' with rfl | he'; rcases ha (0x2080, 0x20E0) (by simp) with hlt | hle <;> [left; right] <;> omega
                rcases List.mem_singleton.mp he' with rfl; exact ha _ (by simp))]
            · simp only [eq_false hw, ↓reduceIte] at hmem07 hmem7t ⊢
              exact fun a ha => (hmem7t a (fun r hr => ha r (by simp at hr; rcases hr with rfl | rfl | rfl <;> simp))).trans
                (hmem07 a (fun r hr => ha r (by simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> simp))))
  have hcompOwner :
      (do
        let out ← (do
          let pr ← (do
            let pr0 ← (do
              let pk ← (HashSpec.query (wireFtsPrf pos who 0 skSeed) : OracleComp HashSpec _)
              let (eL, svL) ← tmLeafM pos who 0 (if (if who = who15 then some x15 else none) = some 0 then some (cw 2) else none)
                (seedNode (pk.extractLsb' 0 128))
              let (eR, svR) ← tmLeafM pos who 1 (if (if who = who15 then some x15 else none) = some 1 then some (cw 2) else none)
                (seedNode (pk.extractLsb' 128 128))
              pure ((eL, eR), svL.or svR))
            let pr1 ← (do
              let pk ← (HashSpec.query (wireFtsPrf pos who 1 skSeed) : OracleComp HashSpec _)
              let (eL, svL) ← tmLeafM pos who 2 (if (if who = who15 then some x15 else none) = some 2 then some (cw 2) else none)
                (seedNode (pk.extractLsb' 0 128))
              let (eR, svR) ← tmLeafM pos who 3 (if (if who = who15 then some x15 else none) = some 3 then some (cw 2) else none)
                (seedNode (pk.extractLsb' 128 128))
              pure ((eL, eR), svL.or svR))
            pure ((pr0.1, pr1.1), pr0.2.or pr1.2))
          let r0 ← ftsMergePairM pos S_TERM 1 who 0 CAPS_TERM_1 false
            (if who = who15 then some (x15 ^^^ 1, cw 1) else none) pr.1.1.1 pr.1.1.2
          let r1 ← ftsMergePairM pos S_TERM 1 who 1 CAPS_TERM_1 false
            (if who = who15 then some (x15 ^^^ 1, cw 1) else none) pr.1.2.1 pr.1.2.2
          pure ((r0.1, r1.1), match pr.2, r0.2.or r1.2 with
            | some nL, some n1 => some (nL, n1)
            | _, _ => none))
        let r ← ftsMergePairM pos S_TERM 0 who 0 CAPS_TERM_0 false
          (if who = who15 then some (x15 / 2 ^^^ 1, cw 0) else none) out.1.1 out.1.2
        pure (r.1, match out.2, r.2 with | some (nL, n1), some n0 => some (nL, n1, n0) | _, _ => none)) =
      (do
        let p0 ← (HashSpec.query (wireFtsPrf pos who 0 skSeed) : OracleComp HashSpec _)
        let (e0, svL0) ← tmLeafM pos who 0 (if (if who = who15 then some x15 else none) = some 0 then some (cw 2) else none)
          (seedNode (p0.extractLsb' 0 128))
        let (e1, svL1) ← tmLeafM pos who 1 (if (if who = who15 then some x15 else none) = some 1 then some (cw 2) else none)
          (seedNode (p0.extractLsb' 128 128))
        let p1 ← (HashSpec.query (wireFtsPrf pos who 1 skSeed) : OracleComp HashSpec _)
        let (e2, svL2) ← tmLeafM pos who 2 (if (if who = who15 then some x15 else none) = some 2 then some (cw 2) else none)
          (seedNode (p1.extractLsb' 0 128))
        let (e3, svL3) ← tmLeafM pos who 3 (if (if who = who15 then some x15 else none) = some 3 then some (cw 2) else none)
          (seedNode (p1.extractLsb' 128 128))
        let save1 := (if who = who15 then some x15 else none).map fun tl => (tl ^^^ 1, cw 1)
        let (e4, sv1a) ← ftsMergePairM pos S_TERM 1 who 0 CAPS_TERM_1 false save1 e0 e1
        let (e5, sv1b) ← ftsMergePairM pos S_TERM 1 who 1 CAPS_TERM_1 false save1 e2 e3
        let save0 := (if who = who15 then some x15 else none).map fun tl => ((tl / 2) ^^^ 1, cw 0)
        let (root, sv0) ← ftsMergePairM pos S_TERM 0 who 0 CAPS_TERM_0 false save0 e4 e5
        let svL := ((svL0.or svL1).or svL2).or svL3
        let sv1 := sv1a.or sv1b
        match svL, sv1, sv0 with
        | some nL, some n1, some n0 => pure (root, some (nL, n1, n0))
        | _, _, _ => pure (root, none)) := by
    have hmap1 : (Option.map (fun tl => (tl ^^^ 1, cw 1)) (if who = who15 then some x15 else none)) =
        (if who = who15 then some (x15 ^^^ 1, cw 1) else none) := by
      by_cases hw : who = who15 <;> simp [hw]
    have hmap0 : (Option.map (fun tl => ((tl / 2) ^^^ 1, cw 0)) (if who = who15 then some x15 else none)) =
        (if who = who15 then some (x15 / 2 ^^^ 1, cw 0) else none) := by
      by_cases hw : who = who15 <;> simp [hw]
    simp only [hmap1, hmap0, bind_assoc, pure_bind]
    congr 1; funext p0; congr 1; funext ⟨e0, svL0⟩; congr 1; funext ⟨e1, svL1⟩
    congr 1; funext p1; congr 1; funext ⟨e2, svL2⟩; congr 1; funext ⟨e3, svL3⟩
    congr 1; funext ⟨e4, sv1a⟩; congr 1; funext ⟨e5, sv1b⟩; congr 1; funext ⟨root, sv0⟩
    have hor : (svL0.or svL1).or (svL2.or svL3) = ((svL0.or svL1).or svL2).or svL3 := by
      cases svL0 <;> cases svL1 <;> cases svL2 <;> cases svL3 <;> rfl
    rw [hor]
    cases ((svL0.or svL1).or svL2).or svL3 <;> cases sv1a.or sv1b <;> cases sv0 <;> rfl
  rw [hcompOwner] at hOwnerRes
  exact hOwnerRes.conseq (by decide) fun t res c ⟨hp, hst, hcyc, hblk, hcal⟩ _ =>
    ⟨hp, by omega, by omega, by omega, by omega⟩

private theorem tmRowGo_spec
    (skSeed : BitVec 128) (pos who15 x15 : Nat) (cw : Cw3)
    (hpos : pos < 2 ^ 37) (hx : x15 < 4) (hwho15 : who15 < 512)
    (hcw0 : cw 0 ≤ 7) (hcw1 : cw 1 ≤ 7) (hcw2 : cw 2 ≤ 11)
    (spT : Word) (hspLo : 0x10000 + 48 ≤ spT.toNat) (hspHi : spT.toNat ≤ RODATA_LO) (hspAl : spT.toNat % 8 = 0)
    (rem : Nat) (hrem : rem ≤ W_FULL) (acc : List Node) (hlen : acc.length = W_FULL - rem)
    (saved : Node × Node × Node)
    (s : MachineState) (hpc : s.pc = if rem = 0 then 0x1f50#64 else 0x1b7c#64)
    (hsp : s.getReg .x2 = spT) (hx4 : s.getReg .x4 = BitVec.ofNat 64 pos)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 x15) (hx9 : s.getReg .x9 = BitVec.ofNat 64 who15)
    (hx18 : s.getReg .x18 = (packCw3 cw).zeroExtend 64)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 (W_FULL - rem))
    (hsk : SkSeedAt s skSeed)
    (hacc : ∀ i < acc.length, RcurSlotAt s i (acc.reverse.getD i 0) ∧ InChain (acc.reverse.getD i 0))
    (hsav : who15 < W_FULL - rem →
      InStep1 saved.1 ∧ InChain saved.2.1 ∧ InChain saved.2.2 ∧
      NarrSlotAt s 4 saved.1 ∧ NarrSlotAt s 5 saved.2.1 ∧ NarrSlotAt s 6 saved.2.2) :
    SimRun signImage s (ftsTermRowGo skSeed pos who15 x15 cw rem acc saved) (rem * 3701)
      (fun t res c =>
        (t.pc = 0x1f50#64 ∧
         t.getReg .x2 = spT ∧
         t.getReg .x4 = BitVec.ofNat 64 pos ∧
         RegsPreserved tmClob s t ∧
         res.1.length = W_FULL ∧
         (∀ i < W_FULL, RcurSlotAt t i (res.1.getD i 0) ∧ InChain (res.1.getD i 0)) ∧
         InStep1 res.2.1 ∧ InChain res.2.2.1 ∧ InChain res.2.2.2 ∧
         NarrSlotAt t 4 res.2.1 ∧ NarrSlotAt t 5 res.2.2.1 ∧ NarrSlotAt t 6 res.2.2.2 ∧
         MemEqOutside (tmMemRanges spT) s t) ∧
        c.steps ≤ rem * 3701 ∧
        c.cycles ≤ rem * 3923 + (rem * 95) * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = rem * 95 ∧ c.calls = rem * 95) := by
  induction rem generalizing acc saved s with
  | zero =>
    simp only [ftsTermRowGo, Nat.zero_mul, Nat.sub_zero, ↓reduceIte] at hpc hlen hx19 hacc hsav ⊢
    obtain ⟨hs1, hs2a, hs2b, hn4, hn5, hn6⟩ := hsav hwho15
    refine simRun_of_steps_val_post (acc.reverse, saved) (Steps.refl s) ?_
    refine ⟨hpc, hsp, hx4, fun _ _ => rfl, by simp [hlen], ?_, hs1, hs2a, hs2b, hn4, hn5, hn6, fun _ _ => rfl⟩
    intro i hi; exact hacc i (by omega)
  | succ rem ih =>
    have hrem_lt : W_FULL - (rem + 1) < W_FULL := by unfold W_FULL at *; omega
    have hnz : rem + 1 ≠ 0 := Nat.succ_ne_zero rem
    simp only [hnz, ↓reduceIte] at hpc
    set who := W_FULL - (rem + 1) with hwho_def
    have hwho512 : who < 512 := hrem_lt
    have ho := tmOwner_spec skSeed pos who15 x15 who cw hpos hx hwho15 hwho512 hcw0 hcw1 hcw2
      spT hspLo hspHi hspAl s hpc hsp hx4 hx8 hx9 hx18 hx19 hsk
    refine (simRun_bind_cost ho (m₂ := rem * 3701) (y₂ := rem * 3923 + (rem * 95) * ORACLE_QUERY_RISCV_CYCLES)
      (b₂ := rem * 95) (k₂ := rem * 95)
      (Q := fun t (res : List Node × (Node × Node × Node)) =>
        t.pc = 0x1f50#64 ∧ t.getReg .x2 = spT ∧ t.getReg .x4 = BitVec.ofNat 64 pos ∧
        RegsPreserved tmClob s t ∧ res.1.length = W_FULL ∧
        (∀ i < W_FULL, RcurSlotAt t i (res.1.getD i 0) ∧ InChain (res.1.getD i 0)) ∧
        InStep1 res.2.1 ∧ InChain res.2.2.1 ∧ InChain res.2.2.2 ∧
        NarrSlotAt t 4 res.2.1 ∧ NarrSlotAt t 5 res.2.2.1 ∧ NarrSlotAt t 6 res.2.2.2 ∧
        MemEqOutside (tmMemRanges spT) s t)
      fun s' ⟨root, sv⟩ ⟨hs'pc, hs'sp, hs'4, hs'8, hs'9, hs'18, hs'19, hregs0, hrtCh, hrcur, hsv, hmem0⟩ => by
        have hpc' : s'.pc = if rem = 0 then 0x1f50#64 else 0x1b7c#64 := by
          rw [hs'pc]; by_cases hr0 : rem = 0 <;> simp [hr0, show who + 1 < 512 ↔ rem ≠ 0 by unfold W_FULL at *; omega]
        have hx19' : s'.getReg .x19 = BitVec.ofNat 64 (W_FULL - rem) := by
          rw [hs'19]; congr 1; unfold W_FULL at *; omega
        have hsk' : SkSeedAt s' skSeed := by
          by_cases hw : who = who15
          · simp only [hw, ↓reduceIte] at hmem0
            exact skSeedAt_of_frame hsk hmem0
              (fun rng hr => by
                rcases List.mem_cons.mp hr with rfl | ha; left; decide
                rcases List.mem_cons.mp ha with rfl | hb; left; decide
                rcases List.mem_cons.mp hb with rfl | hc; left; decide
                rcases List.mem_cons.mp hc with rfl | hd; left; decide
                rcases List.mem_cons.mp hd with rfl | he; left; decide
                rcases List.mem_cons.mp he with rfl | hf; left; omega
                simp at hf; subst hf; left; omega)
              (fun rng hr => by
                rcases List.mem_cons.mp hr with rfl | ha; left; decide
                rcases List.mem_cons.mp ha with rfl | hb; left; decide
                rcases List.mem_cons.mp hb with rfl | hc; left; decide
                rcases List.mem_cons.mp hc with rfl | hd; left; decide
                rcases List.mem_cons.mp hd with rfl | he; left; decide
                rcases List.mem_cons.mp he with rfl | hf; left; omega
                simp at hf; subst hf; left; omega)
          · simp only [hw, ↓reduceIte] at hmem0
            exact skSeedAt_of_frame hsk hmem0
              (fun rng hr => by
                rcases List.mem_cons.mp hr with rfl | ha; left; decide
                rcases List.mem_cons.mp ha with rfl | hb; left; decide
                rcases List.mem_cons.mp hb with rfl | hc; left; decide
                rcases List.mem_cons.mp hc with rfl | hd; left; decide
                simp at hd; subst hd; left; omega)
              (fun rng hr => by
                rcases List.mem_cons.mp hr with rfl | ha; left; decide
                rcases List.mem_cons.mp ha with rfl | hb; left; decide
                rcases List.mem_cons.mp hb with rfl | hc; left; decide
                rcases List.mem_cons.mp hc with rfl | hd; left; decide
                simp at hd; subst hd; left; omega)
        have hacc' : ∀ i < (root :: acc).length,
            RcurSlotAt s' i ((root :: acc).reverse.getD i 0) ∧ InChain ((root :: acc).reverse.getD i 0) := by
          intro i hi
          have hrev : (root :: acc).reverse = acc.reverse ++ [root] := List.reverse_cons
          rw [hrev]
          simp only [List.length_cons] at hi
          by_cases hlt : i < acc.length
          · have hgd : (acc.reverse ++ [root]).getD i 0 = acc.reverse.getD i 0 := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hlt])]
            rw [hgd]
            obtain ⟨hrc, hch⟩ := hacc i hlt
            refine ⟨?_, hch⟩
            have hno : ∀ rng ∈ ([(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600), (0x1800, 0x1820),
                (0x2080, 0x20E0), (0x8000 + 32 * who, 0x8000 + 32 * who + 32), (spT.toNat - 48, spT.toNat)] : List (Nat × Nat)),
                0x8000 + 32 * i + 32 ≤ rng.1 ∨ rng.2 ≤ 0x8000 + 32 * i := by
              intro rng hr
              rcases List.mem_cons.mp hr with rfl | ha; right; omega
              rcases List.mem_cons.mp ha with rfl | hb; right; omega
              rcases List.mem_cons.mp hb with rfl | hc; right; omega
              rcases List.mem_cons.mp hc with rfl | hd; right; omega
              rcases List.mem_cons.mp hd with rfl | he; right; omega
              rcases List.mem_cons.mp he with rfl | hf; left; omega
              simp at hf; subst hf; left; omega
            by_cases hw : who = who15
            · simp only [eq_true hw, ↓reduceIte] at hmem0
              exact rcurSlotAt_of_frame hrc hmem0 (fun rng hr => hno rng (by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)) (by omega)
            · simp only [eq_false hw, ↓reduceIte] at hmem0
              exact rcurSlotAt_of_frame hrc hmem0 (fun rng hr => hno rng (by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp)) (by omega)
          · have heq : i = acc.length := by omega
            subst heq
            have hgd : (acc.reverse ++ [root]).getD acc.length 0 = root := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self]; rfl
            rw [hgd, hlen]; exact ⟨hrcur, hrtCh⟩
        let saved' := match sv with | some t => t | none => saved
        have hsav' : who15 < W_FULL - rem →
            InStep1 saved'.1 ∧ InChain saved'.2.1 ∧ InChain saved'.2.2 ∧
            NarrSlotAt s' 4 saved'.1 ∧ NarrSlotAt s' 5 saved'.2.1 ∧ NarrSlotAt s' 6 saved'.2.2 := by
          intro hlt
          by_cases hw : who = who15
          · simp only [hw, ↓reduceIte] at hsv
            obtain ⟨nL, n1, n0, hsv', hnL, hn1, hn0, hns4, hns5, hns6⟩ := hsv
            simp [saved', hsv']; exact ⟨hnL, hn1, hn0, hns4, hns5, hns6⟩
          · simp only [hw, ↓reduceIte] at hsv hmem0
            have hprev : who15 < W_FULL - (rem + 1) := by unfold W_FULL at *; omega
            obtain ⟨hs1, hs2a, hs2b, hn4, hn5, hn6⟩ := hsav hprev
            simp only [saved', hsv]
            have hnoN : ∀ slot, slot = 4 ∨ slot = 5 ∨ slot = 6 →
                ∀ rng ∈ ([(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600), (0x1800, 0x1820),
                  (0x8000 + 32 * who, 0x8000 + 32 * who + 32)] : List (Nat × Nat)),
                0x2000 + 32 * slot + 32 ≤ rng.1 ∨ rng.2 ≤ 0x2000 + 32 * slot := by
              intro slot hslot rng hr
              rcases List.mem_cons.mp hr with rfl | ha; right; rcases hslot with rfl | rfl | rfl <;> decide
              rcases List.mem_cons.mp ha with rfl | hb; right; rcases hslot with rfl | rfl | rfl <;> decide
              rcases List.mem_cons.mp hb with rfl | hc; right; rcases hslot with rfl | rfl | rfl <;> decide
              rcases List.mem_cons.mp hc with rfl | hd; right; rcases hslot with rfl | rfl | rfl <;> decide
              simp at hd; subst hd; left; rcases hslot with rfl | rfl | rfl <;> omega
            exact ⟨hs1, hs2a, hs2b,
              narrSlotAt_of_frame hn4 hmem0 (hnoN 4 (Or.inl rfl)) (by decide),
              narrSlotAt_of_frame hn5 hmem0 (hnoN 5 (Or.inr (Or.inl rfl))) (by decide),
              narrSlotAt_of_frame hn6 hmem0 (hnoN 6 (Or.inr (Or.inr rfl))) (by decide)⟩
        have htail := ih (by omega) (root :: acc) (by simp [hlen]; unfold W_FULL at *; omega) saved' s' hpc' hs'sp hs'4 hs'8 hs'9
          (hs'18.trans hx18) hx19' hsk' hacc' hsav'
        exact htail.conseq (le_refl _) fun t res c ⟨⟨hpcT, hspT, hx4T, hregsT, hlenT, hrcT, hs1T, hs2aT, hs2bT,
            hn4T, hn5T, hn6T, hmemT⟩, hstT, hcycT, hblkT, hcalT⟩ _ => by
          have hm0' : MemEqOutside (tmMemRanges spT) s s' := by
            by_cases hw : who = who15
            · simp only [eq_true hw, ↓reduceIte] at hmem0
              exact MemEqOutside.mono hmem0 fun r hr => by
                rcases List.mem_cons.mp hr with rfl | ha; exact ⟨(0x1000, 0x1040), by simp [tmMemRanges], by omega, by omega⟩
                rcases List.mem_cons.mp ha with rfl | hb; exact ⟨(0x1200, 0x1220), by simp [tmMemRanges], by omega, by omega⟩
                rcases List.mem_cons.mp hb with rfl | hc; exact ⟨(0x1400, 0x1600), by simp [tmMemRanges], by omega, by omega⟩
                rcases List.mem_cons.mp hc with rfl | hd; exact ⟨(0x1800, 0x1820), by simp [tmMemRanges], by omega, by omega⟩
                rcases List.mem_cons.mp hd with rfl | he; exact ⟨(0x2080, 0x20E0), by simp [tmMemRanges], by omega, by omega⟩
                rcases List.mem_cons.mp he with rfl | hf; exact ⟨(0x8000, 0x10000), by simp [tmMemRanges], by omega, by omega⟩
                rcases List.mem_singleton.mp hf with rfl; exact ⟨(spT.toNat - 48, spT.toNat), by simp [tmMemRanges], by omega, by omega⟩
            · simp only [eq_false hw, ↓reduceIte] at hmem0
              exact MemEqOutside.mono hmem0 fun r hr => by
                rcases List.mem_cons.mp hr with rfl | ha; exact ⟨(0x1000, 0x1040), by simp [tmMemRanges], by omega, by omega⟩
                rcases List.mem_cons.mp ha with rfl | hb; exact ⟨(0x1200, 0x1220), by simp [tmMemRanges], by omega, by omega⟩
                rcases List.mem_cons.mp hb with rfl | hc; exact ⟨(0x1400, 0x1600), by simp [tmMemRanges], by omega, by omega⟩
                rcases List.mem_cons.mp hc with rfl | hd; exact ⟨(0x1800, 0x1820), by simp [tmMemRanges], by omega, by omega⟩
                rcases List.mem_singleton.mp hd with rfl; exact ⟨(0x8000, 0x10000), by simp [tmMemRanges], by omega, by omega⟩
          exact ⟨⟨hpcT, hspT, hx4T, hregs0.trans hregsT (fun _ h => h) (fun _ h => h), hlenT, hrcT,
            hs1T, hs2aT, hs2bT, hn4T, hn5T, hn6T, fun a ha => (hmemT a ha).trans (hm0' a ha)⟩,
            hstT, hcycT, hblkT, hcalT⟩).conseq
      (by omega) fun t res c ⟨⟨hpcT, hspT, hx4T, hregsT, hlenT, hrcT, hs1T, hs2aT, hs2bT,
            hn4T, hn5T, hn6T, hmemT⟩, hst, hcyc, hblk, hcal⟩ _ => by
        have h0 : (rem + 1) * 3701 = 3701 + rem * 3701 := by rw [Nat.add_mul, Nat.one_mul]; omega
        have h1 : (rem + 1) * 3923 = 3923 + rem * 3923 := by rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : ((rem + 1) * 95) * ORACLE_QUERY_RISCV_CYCLES =
            95 * ORACLE_QUERY_RISCV_CYCLES + (rem * 95) * ORACLE_QUERY_RISCV_CYCLES := by
          rw [Nat.add_mul rem 1 95, Nat.one_mul, Nat.add_mul]; omega
        have h3 : (rem + 1) * 95 = 95 + rem * 95 := by rw [Nat.add_mul, Nat.one_mul]; omega
        refine ⟨⟨hpcT, hspT, hx4T, hregsT, hlenT, hrcT, hs1T, hs2aT, hs2bT, hn4T, hn5T, hn6T, hmemT⟩,
          by omega, by omega, by omega, by omega⟩

theorem ftsTermRow_spec
    (skSeed : BitVec 128) (pos who15 x15 : Nat) (termRank : Fin N_TERM)
    (hpos : pos < 2 ^ 37) (hx : x15 < 4) (hwho15 : who15 < 512)
    (spT : Word) (hspLo : 0x10000 + 48 ≤ spT.toNat) (hspHi : spT.toNat ≤ RODATA_LO) (hspAl : spT.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = 0x1b7c#64) (hsp : s.getReg .x2 = spT)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 pos) (hx8 : s.getReg .x8 = BitVec.ofNat 64 x15)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 who15)
    (hx18 : s.getReg .x18 = (packCw3 (decodeTermCw termRank)).zeroExtend 64)
    (hx19 : s.getReg .x19 = 0#64) (hsk : SkSeedAt s skSeed) :
    SimRun signImage s (ftsTermRowM skSeed pos who15 x15 (decodeTermCw termRank)) 1894912
      (fun t res c =>
        (t.pc = 0x1f50#64 ∧
         t.getReg .x2 = spT ∧
         t.getReg .x4 = BitVec.ofNat 64 pos ∧
         RegsPreserved tmClob s t ∧
         res.1.length = W_FULL ∧
         (∀ i < W_FULL, RcurSlotAt t i (res.1.getD i 0) ∧ InChain (res.1.getD i 0)) ∧
         InStep1 res.2.1 ∧ InChain res.2.2.1 ∧ InChain res.2.2.2 ∧
         NarrSlotAt t 4 res.2.1 ∧ NarrSlotAt t 5 res.2.2.1 ∧ NarrSlotAt t 6 res.2.2.2 ∧
         MemEqOutside (tmMemRanges spT) s t) ∧
        c.steps ≤ 1894912 ∧
        c.cycles ≤ 2008576 + 48640 * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 48640 ∧ c.calls = 48640) := by
  have hbd := decodeTermCw_valid termRank
  have hcw0 : decodeTermCw termRank 0 ≤ 7 := hbd.1
  have hcw1 : decodeTermCw termRank 1 ≤ 7 := hbd.2.1
  have hcw2 : decodeTermCw termRank 2 ≤ 11 := hbd.2.2.1
  unfold ftsTermRowM
  have hgo := tmRowGo_spec skSeed pos who15 x15 (decodeTermCw termRank) hpos hx hwho15 hcw0 hcw1 hcw2
    spT hspLo hspHi hspAl W_FULL (le_refl _) [] (by decide) (0, 0, 0) s
    (by simpa [show W_FULL ≠ 0 from by decide] using hpc) hsp hx4 hx8 hx9 hx18
    (by simpa [W_FULL] using hx19) hsk (by intro i hi; simp at hi) (by intro h; simp [W_FULL] at h)
  have hW1 : W_FULL * 3701 = 1894912 := rfl
  have hW2 : W_FULL * 3923 = 2008576 := rfl
  have hW3 : W_FULL * 95 = 48640 := rfl
  rw [hW1, hW2, hW3] at hgo
  exact hgo

end ShrincsGolfCandidate.Cubic3S.Machine.FtsSignTerm
