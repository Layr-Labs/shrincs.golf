import ShrincsGolfCandidate.V3.R2aSigWire
import ShrincsGolfCandidate.V3.SignPack

/-!
# R2a `Spec.Sig` -> wire (`encodeSig`), the signer side of the bridge

`sigNode σ k` is the node `σ` stores in slot `k` (slot `k` at `0x80 + 16 k`; Merkle nodes carry top bit `0`).
`encodeSig σ` is the semantic mirror of the machine pack (`PackSpec.packPuts`): every field's low and high part, the
base-5 limbs of the digits (`hi >> 61` for Merkle nodes, `(hi >> 62) + 4 top` for chain nodes) and the counters,
ORed at their wire positions. `WellFormed σ` holds for every honest signature (radix-5 node forms, cleared auth payload
bits, 112-bit salt node); on it `decodeSig (encodeSig σ) = σ`.
-/

namespace ShrincsGolfCandidate.V3.R2aSigEncode

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.V3 Rv RvCommon UnpackSpec VerifyUnpack PackSpec PackBlocks SignPack R2aSigWire
open ShrincsGolfCandidate.R2a.Spec ShrincsGolfCandidate.R2a.Requests ShrincsGolfCandidate.R2a.Digits

def merkle129 (n : Node) : Node129 := (n.1, n.2, 0)

/-- The BGS node with global index `i < 55` (round `i / 7`, position `i % 7`: guard then edges). -/
def bgsNode (σ : Sig) (i : Nat) : Node129 :=
  if h : i < 49 then
    let r : Fin 7 := ⟨i / 7, by omega⟩
    if hj : i % 7 = 0 then (σ.bgs6 r).guard else (σ.bgs6 r).edges ⟨i % 7 - 1, by omega⟩
  else if hj : i = 49 then σ.bgs7.guard
  else if h5 : i < 55 then σ.bgs7.edges ⟨i - 50, by omega⟩
  else (0, 0, 0)

theorem htL_vals : htL 0 = 20 ∧ htL 1 = 22 ∧ htL 2 = 20 ∧ htL 3 = 23 := by decide
theorem htH_vals : htH 0 = 9 ∧ htH 1 = 10 ∧ htH 2 = 9 ∧ htH 3 = 9 := by decide

/-- The node `σ` stores in slot `k`. -/
def sigNode (σ : Sig) (k : Nat) : Node129 :=
  if k = 0 then merkle129 σ.rand
  else if h : k < 5 then merkle129 (σ.uPath ⟨k - 1, by omega⟩)
  else if h : k < 60 then bgsNode σ (k - 5)
  else if h : k < 80 then (σ.ht 0).wots ⟨k - 60, by rw [htL_vals.1]; omega⟩
  else if h : k < 89 then merkle129 ((σ.ht 0).auth ⟨k - 80, by rw [htH_vals.1]; omega⟩)
  else if h : k < 111 then (σ.ht 1).wots ⟨k - 89, by rw [htL_vals.2.1]; omega⟩
  else if h : k < 121 then merkle129 ((σ.ht 1).auth ⟨k - 111, by rw [htH_vals.2.1]; omega⟩)
  else if h : k < 141 then (σ.ht 2).wots ⟨k - 121, by rw [htL_vals.2.2.1]; omega⟩
  else if h : k < 150 then merkle129 ((σ.ht 2).auth ⟨k - 141, by rw [htH_vals.2.2.1]; omega⟩)
  else if h : k < 173 then (σ.ht 3).wots ⟨k - 150, by rw [htL_vals.2.2.2]; omega⟩
  else if h : k < 182 then merkle129 ((σ.ht 3).auth ⟨k - 173, by rw [htH_vals.2.2.2]; omega⟩)
  else (0, 0, 0)

/-- The base-5 digit a node carries: Merkle `hi >> 61`, chain `(hi >> 62) + 4 top`. -/
def nodeDigit (f : Field) (n : Node129) : Nat :=
  if f.kind = 1 then n.2.1.toNat / 2 ^ 61 else n.2.1.toNat / 2 ^ 62 + 4 * n.2.2.toNat

/-- Per-field form conditions of an honest signature. -/
def fieldWF (σ : Sig) (f : Field) : Prop :=
  let n := sigNode σ f.slot
  n.1.toNat % 2 ^ f.shift = 0 ∧
  (if f.kind = 0 then n.2.1.toNat < 2 ^ f.hiW ∧ n.2.2 = 0
   else if f.kind = 1 then n.2.1.toNat < 5 * 2 ^ 61 ∧ n.2.2 = 0
   else nodeDigit f n < 5)

def WellFormed (σ : Sig) : Prop := ∀ f ∈ fields, fieldWF σ f

/-! ### The semantic pack (mirror of `PackSpec.stepField` / `packPuts`) -/

structure SState where
  acc : Nat
  j : Nat
  g : Nat
  puts : List (Nat × Nat)

def semStep (σ : Sig) (st : SState) (f : Field) : SState :=
  let n := sigNode σ f.slot
  let st := { st with puts := (n.2.1.toNat % 2 ^ f.hiW, f.hiPos) :: (n.1.toNat >>> f.shift, f.pos) :: st.puts }
  if f.kind = 0 then st
  else
    let acc := (st.acc + nodeDigit f n * 5 ^ st.j) % 2 ^ 64
    if st.j + 1 = 27 then { acc := 0, j := 0, g := st.g + 1, puts := (acc, 22829 + 63 * st.g) :: st.puts }
    else { st with acc := acc, j := st.j + 1 }

def semPuts (σ : Sig) : List (Nat × Nat) :=
  let st := fields.foldl (semStep σ) ⟨0, 0, 0, []⟩
  (st.acc, 22829 + 63 * st.g) :: st.puts |>.reverse |>.append
    [(σ.ctrFts.toNat, 23252), ((σ.ht 0).ctr.toNat, 23269), ((σ.ht 1).ctr.toNat, 23292),
      ((σ.ht 2).ctr.toNat, 23315), ((σ.ht 3).ctr.toNat, 23338)]

def orPack (P : Nat) : List (Nat × Nat) → Nat
  | [] => P
  | (v, pos) :: ps => orPack (P ||| (v <<< pos)) ps

def encNat (σ : Sig) : Nat := orPack 0 (semPuts σ)

/-- The wire of a signature. -/
def encodeSig (σ : Sig) : R2aSigWire.Wire := BitVec.ofNat (8 * Images.SIG_BYTES) (encNat σ)

/-! ### The machine pack produces `encodeSig` -/

structure SlotsHold (s : MachineState) (σ : Sig) : Prop where
  lo : ∀ k, k < 182 → s.getMem (BitVec.ofNat 64 (0x80 + 16 * k)) = (sigNode σ k).1
  hi : ∀ k, k < 182 → s.getMem (BitVec.ofNat 64 (0x88 + 16 * k)) = (sigNode σ k).2.1
  top : ∀ f ∈ fields, f.kind = 2 →
    ((s.getMem (BitVec.ofNat 64 (maskAddrOf f.slot)) >>> f.bit) &&& 1) = topBit64 (sigNode σ f.slot).2.2
  fts : s.getMem 0x2400 = BitVec.ofNat 64 σ.ctrFts.toNat
  ht : ∀ l : Fin 4, s.getMem (BitVec.ofNat 64 (0x23e0 + 8 * l.val)) = BitVec.ofNat 64 (σ.ht l).ctr.toNat

/-- pZero writes only the slot area and its copy. -/
def zeroKeep : List Nat := [0x2400, 0x23e0, 0x23e8, 0x23f0, 0x23f8, 0x2408, 0x2410, 0x2418, 0x2420, 0x2428]
theorem zero_keep : (zeroKeep.all fun a => (memLookup pZero.res.st.mem (BitVec.ofNat 64 a)).isNone) = true := by
  decide +kernel

theorem ps1_keep (s : MachineState) {a : Nat} (ha : a ∈ zeroKeep) :
    (ps1 s).getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
  have h := zero_keep
  rw [List.all_eq_true] at h
  exact mem_miss zero_lit (h a ha) s

theorem fields_slot_lt : (fields.all fun f => decide (f.slot < 182)) = true := by decide +kernel
theorem fields_kinds : (fields.all fun f => decide (f.kind ≤ 2) && (if f.kind = 0 then f.hiW == 48 else
    if f.kind = 1 then f.hiW == 61 else f.hiW == 62) && decide (f.shift < 64)) = true := by decide +kernel

theorem field_props {f : Field} (hf : f ∈ fields) :
    f.slot < 182 ∧ f.kind ≤ 2 ∧ (if f.kind = 0 then f.hiW = 48 else if f.kind = 1 then f.hiW = 61 else f.hiW = 62) ∧
      f.shift < 64 := by
  have h1 := fields_slot_lt
  have h2 := fields_kinds
  rw [List.all_eq_true] at h1 h2
  have a := h1 f hf
  have b := h2 f hf
  simp only [decide_eq_true_eq] at a
  simp only [Bool.and_eq_true, decide_eq_true_eq] at b
  refine ⟨a, b.1.1, ?_, b.2⟩
  have c := b.1.2
  split <;> split at c <;> simp_all

theorem neg_shift (W : Nat) (hW : W = 48 ∨ W = 61 ∨ W = 62) :
    (0 - BitVec.ofNat 64 W).toNat % 64 = 64 - W := by
  rcases hW with rfl | rfl | rfl <;> decide

theorem low_bits (w : Word) (k : Nat) (hk : k ≤ 64) :
    ((w <<< k) >>> k).toNat = w.toNat % 2 ^ (64 - k) := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    show 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self]
  simp

theorem chain_digit (x : Word) (t : BitVec 1) :
    ((x >>> ((62 : Word).toNat % 64)) ||| (topBit64 t <<< ((2 : Word).toNat % 64))).toNat =
      x.toNat / 2 ^ 62 + 4 * t.toNat := by
  have ht : t.toNat < 2 := t.isLt
  have hx : x.toNat / 2 ^ 62 < 2 ^ 2 := by
    have := x.isLt
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    calc x.toNat < 2 ^ 64 := this
      _ = 2 ^ 2 * 2 ^ 62 := by decide
  rw [show (62 : Word).toNat % 64 = 62 from rfl, show (2 : Word).toNat % 64 = 2 from rfl,
    BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  have htop : (topBit64 t).toNat = t.toNat := by
    unfold topBit64
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [htop, Nat.mod_eq_of_lt (show t.toNat * 2 ^ 2 < 2 ^ 64 by omega), Nat.or_comm,
    show t.toNat * 2 ^ 2 = 2 ^ 2 * t.toNat by ring, ← Nat.two_pow_add_eq_or_of_lt hx]
  ring

section Vals
variable {s : MachineState} {σ : Sig} (hs : SlotsHold s σ)
include hs

theorem ldT_lo {f : Field} (hf : f ∈ fields) :
    (ldT (0x4000 + 16 * f.slot)).eval (ps1 s) = (sigNode σ f.slot).1 := by
  have hk := (field_props hf).1
  show (ps1 s).getMem (BitVec.ofNat 64 (0x4000 + 16 * f.slot)) = _
  rw [show BitVec.ofNat 64 (0x4000 + 16 * f.slot) = copyAddr (2 * f.slot) by
    unfold copyAddr; congr 1; omega, pack_copy s (2 * f.slot) (by omega),
    show 0x80 + 8 * (2 * f.slot) = 0x80 + 16 * f.slot by omega]
  exact hs.lo _ hk

theorem ldT_hi {f : Field} (hf : f ∈ fields) :
    (ldT (0x4008 + 16 * f.slot)).eval (ps1 s) = (sigNode σ f.slot).2.1 := by
  have hk := (field_props hf).1
  show (ps1 s).getMem (BitVec.ofNat 64 (0x4008 + 16 * f.slot)) = _
  rw [show BitVec.ofNat 64 (0x4008 + 16 * f.slot) = copyAddr (2 * f.slot + 1) by
    unfold copyAddr; congr 1; omega, pack_copy s (2 * f.slot + 1) (by omega),
    show 0x80 + 8 * (2 * f.slot + 1) = 0x88 + 16 * f.slot by omega]
  exact hs.hi _ hk

theorem loPut_val {f : Field} (hf : f ∈ fields) :
    ((loPut f).v.eval (ps1 s)).toNat = (sigNode σ f.slot).1.toNat >>> f.shift := by
  have hsh := (field_props hf).2.2.2
  simp only [loPut, mkBin_eval, BinOp.eval, E.eval, ldT_lo hs hf, BitVec.toNat_ushiftRight]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show f.shift < 2 ^ 64 from lt_trans hsh (by decide)),
    Nat.mod_eq_of_lt hsh]

theorem hiPut_val {f : Field} (hf : f ∈ fields) :
    ((hiPut f).v.eval (ps1 s)).toNat = (sigNode σ f.slot).2.1.toNat % 2 ^ f.hiW := by
  have hp := field_props hf
  have hW : f.hiW = 48 ∨ f.hiW = 61 ∨ f.hiW = 62 := by
    have := hp.2.2.1
    split at this
    · exact Or.inl this
    · split at this
      · exact Or.inr (Or.inl this)
      · exact Or.inr (Or.inr this)
  have hW64 : f.hiW ≤ 64 := by omega
  simp only [hiPut, mkBin_eval, BinOp.eval, E.eval, ldT_hi hs hf, neg_shift _ hW]
  rw [low_bits _ _ (by omega), show 64 - (64 - f.hiW) = f.hiW by omega]

theorem digT_val {f : Field} (hf : f ∈ fields) (hk : f.kind ≠ 0) :
    ((digT f).eval (ps1 s)).toNat = nodeDigit f (sigNode σ f.slot) := by
  have hp := field_props hf
  unfold digT nodeDigit
  split
  · rename_i h1
    simp only [mkBin_eval, BinOp.eval, E.eval, ldT_hi hs hf, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  · rename_i h1
    have h2 : f.kind = 2 := by omega
    have hmask : (ldT (maskAddrOf f.slot)).eval (ps1 s) = s.getMem (BitVec.ofNat 64 (maskAddrOf f.slot)) := by
      show (ps1 s).getMem _ = _
      apply ps1_keep
      unfold maskAddrOf zeroKeep
      split <;> (try split) <;> (try split) <;> (try split) <;> simp
    have hbit : (f.bit : Nat) < 64 := by
      have := fields_ok
      rw [List.all_eq_true] at this
      have := this f hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.2
    have eb : (BitVec.ofNat 64 f.bit).toNat % 64 = f.bit := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show f.bit < 2 ^ 64 from lt_trans hbit (by decide)),
        Nat.mod_eq_of_lt hbit]
    simp only [mkBin_eval, BinOp.eval, E.eval, ldT_hi hs hf, hmask, eb, hs.top f hf h2]
    exact chain_digit _ _

end Vals

def evalPut (t : MachineState) (p : Put) : Nat × Nat := ((p.v.eval t).toNat, p.pos)

theorem packNat_orPack (t : MachineState) : ∀ (ps : List Put) (P : Nat),
    packNat t P ps = orPack P (ps.map (evalPut t))
  | [], _ => rfl
  | p :: ps, P => by
    simp only [packNat, List.map_cons, evalPut, orPack]
    exact packNat_orPack t ps _

def Inv (t : MachineState) (d : DState) (e : SState) : Prop :=
  (d.acc.eval t).toNat = e.acc ∧ d.j = e.j ∧ d.g = e.g ∧ d.puts.map (evalPut t) = e.puts ∧ d.j < 27

section Sim
variable {s : MachineState} {σ : Sig} (hs : SlotsHold s σ)
include hs

theorem step_inv {d : DState} {e : SState} {f : Field} (hf : f ∈ fields) (h : Inv (ps1 s) d e) :
    Inv (ps1 s) (stepField d f) (semStep σ e f) := by
  obtain ⟨hacc, hj, hg, hputs, hj27⟩ := h
  have hlo := loPut_val hs hf
  have hhi := hiPut_val hs hf
  have hpl : (loPut f).pos = f.pos := rfl
  have hph : (hiPut f).pos = f.hiPos := rfl
  unfold stepField semStep
  by_cases hk : f.kind = 0
  · simp only [hk, if_true]
    refine ⟨hacc, hj, hg, ?_, hj27⟩
    simp only [List.map_cons, hputs, evalPut, hlo, hhi, hpl, hph]
  · simp only [hk, if_false]
    have hdig := digT_val hs hf hk
    rw [hj]
    have hj27' : e.j < 27 := hj ▸ hj27
    have hpow : (BitVec.ofNat 64 (5 ^ e.j)).toNat = 5 ^ e.j := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show e.j ≤ 26 by omega))
        (by decide))
    have hacc' : ((mkAdd d.acc (mkBin .mul (digT f) (.c (BitVec.ofNat 64 (5 ^ e.j))))).eval (ps1 s)).toNat =
        (e.acc + nodeDigit f (sigNode σ f.slot) * 5 ^ e.j) % 2 ^ 64 := by
      rw [mkAdd_eval, mkBin_eval]
      simp only [BinOp.eval, E.eval, BitVec.toNat_add, BitVec.toNat_mul, hpow, hdig, hacc]
      rw [Nat.add_mod_mod]
    split
    · rename_i h27
      refine ⟨rfl, rfl, by simp [hg], ?_, by simp⟩
      simp only [List.map_cons, hputs, evalPut, hlo, hhi, hacc', hg, hpl, hph]
    · rename_i h27
      refine ⟨hacc', rfl, hg, ?_, by simp; omega⟩
      simp only [List.map_cons, hputs, evalPut, hlo, hhi, hpl, hph]

theorem fold_inv : ∀ (fs : List Field) (d : DState) (e : SState), (∀ f ∈ fs, f ∈ fields) →
    Inv (ps1 s) d e → Inv (ps1 s) (fs.foldl stepField d) (fs.foldl (semStep σ) e)
  | [], _, _, _, h => h
  | f :: fs, d, e, hsub, h => by
    simp only [List.foldl_cons]
    exact fold_inv fs _ _ (fun g hg => hsub g (List.mem_cons_of_mem _ hg))
      (step_inv hs (hsub f List.mem_cons_self) h)

end Sim

section Final
variable {s : MachineState} {σ : Sig} (hs : SlotsHold s σ)
include hs

theorem ctr_val (a : Nat) (ha : a ∈ zeroKeep) (c : Nat) (hc : c < 2 ^ 64)
    (hm : s.getMem (BitVec.ofNat 64 a) = BitVec.ofNat 64 c) : ((ldT a).eval (ps1 s)).toNat = c := by
  show ((ps1 s).getMem (BitVec.ofNat 64 a)).toNat = c
  rw [ps1_keep s ha, hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

theorem puts_eval : packPuts.map (evalPut (ps1 s)) = semPuts σ := by
  have hinit : Inv (ps1 s) ⟨.c 0, 0, 0, []⟩ ⟨0, 0, 0, []⟩ := ⟨rfl, rfl, rfl, rfl, by decide⟩
  obtain ⟨hacc, hj, hg, hputs, _⟩ := fold_inv hs fields _ _ (fun f hf => hf) hinit
  have c0 := ctr_val hs 0x2400 (by simp [zeroKeep]) _ (lt_trans σ.ctrFts.isLt (by decide)) hs.fts
  have c1 := ctr_val hs 0x23e0 (by simp [zeroKeep]) _ (lt_trans (σ.ht 0).ctr.isLt (by decide)) (hs.ht 0)
  have c2 := ctr_val hs 0x23e8 (by simp [zeroKeep]) _ (lt_trans (σ.ht 1).ctr.isLt (by decide)) (hs.ht 1)
  have c3 := ctr_val hs 0x23f0 (by simp [zeroKeep]) _ (lt_trans (σ.ht 2).ctr.isLt (by decide)) (hs.ht 2)
  have c4 := ctr_val hs 0x23f8 (by simp [zeroKeep]) _ (lt_trans (σ.ht 3).ctr.isLt (by decide)) (hs.ht 3)
  unfold packPuts semPuts ctrPuts
  simp only [List.map_append, List.map_reverse, List.map_cons, List.map_nil, hputs, evalPut, hacc, hg,
    c0, c1, c2, c3, c4]
  rfl

theorem pack_val : packNat (ps1 s) 0 packPuts = encNat σ := by
  rw [packNat_orPack, puts_eval hs]; rfl

end Final

/-- Low bytes of a natural number reassemble it modulo `2^(8 n)`. -/
theorem byte_sum' (x : Nat) : ∀ n : Nat,
    (∑ i ∈ Finset.range n, (x / 2 ^ (8 * i) % 256) * 2 ^ (8 * i)) = x % 2 ^ (8 * n)
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [Finset.sum_range_succ, byte_sum' x n, show 8 * (n + 1) = 8 * n + 8 by omega, pow_add]
    conv_rhs =>
      rw [← Nat.mod_add_div (x % (2 ^ (8 * n) * 2 ^ 8)) (2 ^ (8 * n)),
        Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self]
    rw [Nat.mul_comm (2 ^ (8 * n))]
    rfl

theorem byte_of_word (A k : Nat) (hk : k + 8 ≤ 64) : (A % 2 ^ 64) / 2 ^ k % 256 = A / 2 ^ k % 256 := by
  rw [show (256 : Nat) = 2 ^ 8 by norm_num]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hj : j < 8
  · simp [hj, show j + k < 64 by omega]
  · simp [hj]

theorem readBuffer_dwords (t : MachineState) (E n : Nat) (hn : n ≤ 8 * 366)
    (hw : ∀ q, q < 366 → t.getMem (BitVec.ofNat 64 (0x80 + 8 * q)) = dword E q) :
    readBuffer t 0x80 n = BitVec.ofNat (8 * n) E := by
  unfold readBuffer
  have hbytes : ∀ i ∈ Finset.range n, (t.getByte (BitVec.ofNat 64 (0x80 + i))).toNat * 2 ^ (8 * i) =
      (E / 2 ^ (8 * i) % 256) * 2 ^ (8 * i) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    congr 1
    have hq : i / 8 < 366 := by omega
    rw [show 0x80 + i = 0x80 + 8 * (i / 8) + i % 8 by omega,
      byteAt_toNat t 0x80 (i / 8) (i % 8) (Nat.mod_lt _ (by decide)) (by decide) (by omega),
      hw _ hq]
    unfold dword
    rw [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, byte_of_word _ _ (by omega), Nat.div_div_eq_div_mul,
      ← pow_add, show 64 * (i / 8) + 8 * (i % 8) = 8 * i by omega]
  rw [Finset.sum_congr rfl hbytes, byte_sum' E n]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat]


/-- The signer's output: the pack of a state holding `σ`'s slot encodings is `encodeSig σ`. -/
theorem pack_encode {s : MachineState} {σ : Sig} (hs : SlotsHold s σ) :
    readBuffer (ps2 s) 0x80 2920 = encodeSig σ :=
  readBuffer_dwords (ps2 s) (encNat σ) 2920 (by decide) (fun q hq => by
    rw [show BitVec.ofNat 64 (0x80 + 8 * q) = outAddr q from rfl, pack_wire s q hq, pack_val hs])

end ShrincsGolfCandidate.V3.R2aSigEncode
