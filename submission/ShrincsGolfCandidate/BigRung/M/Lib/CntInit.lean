/-
M.Lib.CntInit. Support for CNTINIT, the start-up routine of sign and verify that builds the count tables CNTA
and CNTB (table bytes 0..511, `DATA.base .. DATA.base + 512`) with a prefix-sum recurrence, instead of loading
them. The routine addresses the table absolutely (`lui a0, 0x1000; addi a0, a0, -640`), so its whole run is one
symbolic path (`pathRun`, branches on concrete loop counters) whose memory writes are at closed addresses with
constant values. Started from `seed` (the 64 table doublewords known to be zero), the path's final memory is a
literal list; `lookW` reads it and `decide` checks it against `Image.dataDw`.
-/
import ShrincsGolfCandidate.BigRung.M.Lib.Block
import ShrincsGolfCandidate.BigRung.Image.Data

namespace ShrincsGolfCandidate.BigRung.M.Lib.CntInit

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv

/-- Table doubleword `j` (`j < 64`: the count tables). -/
def tabAddr (j : ℕ) : Word := BitVec.ofNat 64 (Rv.DATA.base + 8 * j)

/-- The count-table region `DATA.base .. DATA.base + 512`. -/
def InTab (a : Word) : Prop := Rv.DATA.base ≤ a.toNat ∧ a.toNat < Rv.DATA.base + 512

instance (a : Word) : Decidable (InTab a) := by unfold InTab; infer_instance

/-- The symbolic memory the init path starts from: the 64 table doublewords are zero. -/
def seedMem : SymMem := (List.range 64).map fun j => (⟨none, tabAddr j⟩, .c 0)

def seed : SymState := ⟨RegFile.init, seedMem, []⟩

theorem memEval_zeroes (s : MachineState) : ∀ (L : SymMem),
    (∀ p ∈ L, p.2 = .c 0 ∧ s.getMem (p.1.eval s) = 0) → ∀ a, memEval s L a = s.getMem a
  | [], _, _ => rfl
  | (k, v) :: ws, h, a => by
    simp only [memEval]
    split_ifs with hk
    · obtain ⟨hv, hz⟩ := h _ (List.mem_cons_self ..)
      simp only at hv hz
      rw [hv, hk, hz]; rfl
    · exact memEval_zeroes s ws (fun p hp => h p (List.mem_cons_of_mem _ hp)) a

theorem seed_toState (s : MachineState) (pc : Word) (hpc : s.pc = pc)
    (hz : ∀ j < 64, s.getMem (tabAddr j) = 0) : seed.toState s pc = s := by
  apply MachineState.ext'
  all_goals first
    | rfl
    | exact hpc
    | exact hpc.symm
    | (funext r; cases r <;> rfl)
    | (funext a
       change memEval s seedMem a = s.getMem a
       apply memEval_zeroes
       intro p hp
       simp only [seedMem, List.mem_map, List.mem_range] at hp
       obtain ⟨j, hj, rfl⟩ := hp
       exact ⟨rfl, hz j hj⟩)

/-- A path run from the seeded state. -/
theorem block_seed {cfg : Config} {image : Image} {stop pc : Word} {fuel : ℕ} {r : Result}
    (h : pathRun cfg image stop fuel pc seed = some r) (s : MachineState) (hpc : s.pc = pc)
    (hz : ∀ j < 64, s.getMem (tabAddr j) = 0) (hobl : ∀ o ∈ r.st.obl, o.holds s) :
    Steps image s r.steps r.cycles (r.toState s) := by
  have := pathRun_sound cfg image stop s _ _ _ _ h hobl
  rw [seed_toState s pc hpc hz] at this
  exact this.1

/-- A seed with zeros at arbitrary closed addresses. -/
def seedOf (ks : List Word) : SymState := ⟨RegFile.init, ks.map fun k => (⟨none, k⟩, .c 0), []⟩

theorem seedOf_toState (ks : List Word) (s : MachineState) (pc : Word) (hpc : s.pc = pc)
    (hz : ∀ k ∈ ks, s.getMem k = 0) : (seedOf ks).toState s pc = s := by
  apply MachineState.ext'
  all_goals first
    | rfl
    | exact hpc
    | exact hpc.symm
    | (funext r; cases r <;> rfl)
    | (funext a
       change memEval s (ks.map fun k => (⟨none, k⟩, .c 0)) a = s.getMem a
       apply memEval_zeroes
       intro p hp
       simp only [List.mem_map] at hp
       obtain ⟨k, hk, rfl⟩ := hp
       exact ⟨rfl, hz k hk⟩)

theorem block_seedOf {cfg : Config} {image : Image} {stop pc : Word} {fuel : ℕ} {r : Result} {ks : List Word}
    (h : pathRun cfg image stop fuel pc (seedOf ks) = some r) (s : MachineState) (hpc : s.pc = pc)
    (hz : ∀ k ∈ ks, s.getMem k = 0) (hobl : ∀ o ∈ r.st.obl, o.holds s) :
    Steps image s r.steps r.cycles (r.toState s) := by
  have := pathRun_sound cfg image stop s _ _ _ _ h hobl
  rw [seedOf_toState ks s pc hpc hz] at this
  exact this.1

/-- All keys closed and below `b`. -/
def keysBelow (b : ℕ) : SymMem → Bool
  | [] => true
  | (⟨none, k⟩, _) :: ws => decide (b ≤ k.toNat) && keysBelow b ws
  | (⟨some _, _⟩, _) :: _ => false

theorem memEval_below (s : MachineState) (b : ℕ) : ∀ (L : SymMem) (a : Word), keysBelow b L = true → a.toNat < b →
    memEval s L a = s.getMem a
  | [], _, _, _ => rfl
  | (⟨none, k⟩, e) :: ws, a, h, ha => by
    simp only [keysBelow, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [memEval, Addr.eval]
    have hk : ¬ a = k := by rintro rfl; omega
    simp only [hk, if_false]
    exact memEval_below s b ws a h.2 ha
  | (⟨some _, _⟩, _) :: _, _, h, _ => by simp [keysBelow] at h

/-- Lookup of a closed address in a symbolic memory whose keys are closed; `none` when undetermined. -/
def lookW : SymMem → Word → Option Word
  | [], _ => none
  | (⟨none, k⟩, .c v) :: ws, a => if a = k then some v else lookW ws a
  | (⟨none, k⟩, _) :: ws, a => if a = k then none else lookW ws a
  | (⟨some _, _⟩, _) :: _, _ => none

theorem lookW_sound (s : MachineState) : ∀ (L : SymMem) (a v : Word), lookW L a = some v → memEval s L a = v
  | [], _, _, h => by simp [lookW] at h
  | (⟨none, k⟩, e) :: ws, a, v, h => by
    simp only [memEval, Addr.eval]
    by_cases hk : a = k
    · cases e <;> simp [lookW, hk] at h ⊢
      exact h
    · simp only [hk, if_false]
      cases e <;> simp only [lookW, if_neg hk] at h <;> exact lookW_sound s ws a v h
  | (⟨some _, _⟩, _) :: _, _, _, h => by simp [lookW] at h

/-- All keys closed and inside the table region. -/
def keysInTab : SymMem → Bool
  | [] => true
  | (⟨none, k⟩, _) :: ws => (decide (Rv.DATA.base ≤ k.toNat ∧ k.toNat < Rv.DATA.base + 512)) && keysInTab ws
  | (⟨some _, _⟩, _) :: _ => false

theorem memEval_miss (s : MachineState) : ∀ (L : SymMem) (a : Word), keysInTab L = true → ¬ InTab a →
    memEval s L a = s.getMem a
  | [], _, _, _ => rfl
  | (⟨none, k⟩, e) :: ws, a, h, ha => by
    simp only [keysInTab, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [memEval, Addr.eval]
    have hk : ¬ a = k := by rintro rfl; exact ha h.1
    simp only [hk, if_false]
    exact memEval_miss s ws a h.2 ha
  | (⟨some _, _⟩, _) :: _, _, h, _ => by simp [keysInTab] at h

/-- All keys closed and outside the table region. -/
def keysOutTab : SymMem → Bool
  | [] => true
  | (⟨none, k⟩, _) :: ws => (decide ¬(Rv.DATA.base ≤ k.toNat ∧ k.toNat < Rv.DATA.base + 512)) && keysOutTab ws
  | (⟨some _, _⟩, _) :: _ => false

theorem memEval_inTab (s : MachineState) : ∀ (L : SymMem) (a : Word), keysOutTab L = true → InTab a →
    memEval s L a = s.getMem a
  | [], _, _, _ => rfl
  | (⟨none, k⟩, e) :: ws, a, h, ha => by
    simp only [keysOutTab, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [memEval, Addr.eval]
    have hk : ¬ a = k := by rintro rfl; exact h.1 ha
    simp only [hk, if_false]
    exact memEval_inTab s ws a h.2 ha
  | (⟨some _, _⟩, _) :: _, _, h, _ => by simp [keysOutTab] at h

theorem tab_in (j : ℕ) (hj : j < 64) : InTab (tabAddr j) := by
  unfold InTab tabAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [Rv.DATA]; omega)]; omega

end ShrincsGolfCandidate.BigRung.M.Lib.CntInit
