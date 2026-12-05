import ShrincsGolfCandidate.V3.UnpackSpec

/-!
# R2a wire pack: specification and generic semantics

The pack ORs each wire field into zeroed output dwords (`Pput`). `putTerm` is the exact symbolic update the machine
performs (built with the executor's own `mkBin` / `mkAdd`), `packPuts` the exact put sequence (field lows/highs in wire
order, a base-5 limb flush after every 27 digits, the last limb, the five counters), and `fold_eval` turns the
term memory into `dword (packNat ..)`: the output dwords of the OR of every put value shifted to its wire position.
-/

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.V3 Rv RvCommon UnpackSpec

namespace ShrincsGolfCandidate.V3.PackSpec

/-- Dword `q` of a packed number. -/
def dword (P q : Nat) : Word := BitVec.ofNat 64 (P >>> (64 * q))

theorem dword_put (P V pos q : Nat) (hV : V < 2 ^ 64) :
    dword (P ||| (V <<< pos)) q =
      if q = pos / 64 then dword P q ||| (BitVec.ofNat 64 V <<< (pos % 64))
      else if q = pos / 64 + 1 then dword P q ||| ((BitVec.ofNat 64 V >>> 1) >>> (63 - pos % 64))
      else dword P q := by
  have hVb : ∀ k, 64 ≤ k → V.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hV (Nat.pow_le_pow_right (by decide) hk))
  have hV' : ∀ k, (decide (k < 64) && V.testBit k) = V.testBit k := by
    intro k
    by_cases hk : k < 64
    · simp [hk]
    · simp [hk, hVb k (by omega)]
  split
  · rename_i hq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [dword, BitVec.getLsbD_or, BitVec.getLsbD_ofNat, BitVec.getLsbD_shiftLeft, hi, decide_true,
      Bool.true_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hr : i < pos % 64
    · simp [hr, show ¬ pos ≤ 64 * q + i by omega]
    · simp only [hr, decide_false, Bool.not_false, Bool.true_and, show pos ≤ 64 * q + i by omega, decide_true,
        show 64 * q + i - pos = i - pos % 64 by omega, hV']
  · split
    · rename_i hq1 hq2
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [dword, BitVec.getLsbD_or, BitVec.getLsbD_ofNat, BitVec.getLsbD_ushiftRight, hi, decide_true,
        Bool.true_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft,
        show pos ≤ 64 * q + i by omega, show 64 * q + i - pos = 1 + (63 - pos % 64 + i) by omega, hV']
    · rename_i hq1 hq2
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [dword, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit_shiftRight,
        Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hp : pos ≤ 64 * q + i
      · simp [hp, hVb _ (show 64 ≤ 64 * q + i - pos by omega)]
      · simp [hp]

/-- One machine put: value term and wire bit position. -/
structure Put where
  v : E
  pos : Nat

/-- The machine's Pput on a term memory indexed by output dword. -/
def putTerm (M : Nat → E) (p : Put) : Nat → E := fun q =>
  if q = p.pos / 64 then mkBin .or (M q) (mkBin .sll p.v (.c (BitVec.ofNat 64 (p.pos % 64))))
  else if q = p.pos / 64 + 1 then
    mkBin .or (M q) (mkBin .srl (mkBin .srl p.v (.c 1)) (.c (BitVec.ofNat 64 (p.pos % 64) ^^^ 63)))
  else M q

/-- The packed number of a put list (values evaluated in state `s`). -/
def packNat (s : MachineState) (P : Nat) : List Put → Nat
  | [] => P
  | p :: ps => packNat s (P ||| ((p.v.eval s).toNat <<< p.pos)) ps

theorem putTerm_eval (s : MachineState) (M : Nat → E) (P : Nat) (p : Put) (q : Nat)
    (hM : (M q).eval s = dword P q) :
    (putTerm M p q).eval s = dword (P ||| ((p.v.eval s).toNat <<< p.pos)) q := by
  have hr : (BitVec.ofNat 64 (p.pos % 64)).toNat % 64 = p.pos % 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show p.pos % 64 < 2 ^ 64 from lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  have hx : (BitVec.ofNat 64 (p.pos % 64) ^^^ 63).toNat % 64 = 63 - p.pos % 64 := by
    have h := Nat.mod_lt p.pos (show 64 > 0 by decide)
    generalize p.pos % 64 = r at h ⊢
    interval_cases r <;> decide
  rw [dword_put _ _ _ _ (BitVec.isLt _)]
  unfold putTerm
  split
  · simp only [mkBin_eval, BinOp.eval, hM, E.eval, hr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · split
    · simp only [mkBin_eval, BinOp.eval, hM, E.eval, hx, BitVec.ofNat_toNat, BitVec.setWidth_eq,
        show (1 : Word).toNat % 64 = 1 from rfl]
    · exact hM

theorem fold_eval (s : MachineState) (q : Nat) : ∀ (ps : List Put) (M : Nat → E) (P : Nat),
    (M q).eval s = dword P q → ((ps.foldl putTerm M) q).eval s = dword (packNat s P ps) q
  | [], _, _, hM => hM
  | p :: ps, M, P, hM => fold_eval s q ps (putTerm M p) _ (putTerm_eval s M P p q hM)

/-! ### The pack's put sequence (machine order) -/

def ldT (a : Nat) : E := .ld (.c (BitVec.ofNat 64 a))

/-- The chain-top mask word of a chain slot. -/
def maskAddrOf (slot : Nat) : Nat :=
  if slot < 60 then 0x2408 else if slot < 89 then 0x2410 else if slot < 121 then 0x2418
  else if slot < 150 then 0x2420 else 0x2428

def loPut (f : Field) : Put :=
  ⟨mkBin .srl (ldT (0x4000 + 16 * f.slot)) (.c (BitVec.ofNat 64 f.shift)), f.pos⟩

def hiPut (f : Field) : Put :=
  ⟨mkBin .srl (mkBin .sll (ldT (0x4008 + 16 * f.slot)) (.c (0 - BitVec.ofNat 64 f.hiW)))
    (.c (0 - BitVec.ofNat 64 f.hiW)), f.hiPos⟩

/-- The digit the pack reads back from a slot: `hi >> 61` (Merkle), `(hi >> 62) | top << 2` (chain). -/
def digT (f : Field) : E :=
  if f.kind = 1 then mkBin .srl (ldT (0x4008 + 16 * f.slot)) (.c 61)
  else mkBin .or (mkBin .srl (ldT (0x4008 + 16 * f.slot)) (.c 62))
    (mkBin .sll (mkBin .and (mkBin .srl (ldT (maskAddrOf f.slot)) (.c (BitVec.ofNat 64 f.bit))) (.c 1)) (.c 2))

structure DState where
  acc : E
  j : Nat
  g : Nat
  puts : List Put

def stepField (st : DState) (f : Field) : DState :=
  let st := { st with puts := hiPut f :: loPut f :: st.puts }
  if f.kind = 0 then st
  else
    let acc := mkAdd st.acc (mkBin .mul (digT f) (.c (BitVec.ofNat 64 (5 ^ st.j))))
    if st.j + 1 = 27 then
      { acc := .c 0, j := 0, g := st.g + 1, puts := ⟨acc, 22829 + 63 * st.g⟩ :: st.puts }
    else { st with acc := acc, j := st.j + 1 }

def ctrPuts : List Put :=
  [⟨ldT 0x2400, 23252⟩, ⟨ldT 0x23e0, 23276⟩, ⟨ldT 0x23e8, 23299⟩, ⟨ldT 0x23f0, 23322⟩, ⟨ldT 0x23f8, 23345⟩]

def packPuts : List Put :=
  let st := fields.foldl stepField ⟨.c 0, 0, 0, []⟩
  (⟨st.acc, 22829 + 63 * st.g⟩ :: st.puts).reverse ++ ctrPuts


end ShrincsGolfCandidate.V3.PackSpec
