import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.S2795.Machine.Rod

/-! # Start state of the keygen program -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-- Start of the data section and first stack pointer of keygen. -/
abbrev KG_SP69 : Nat := 0xfffd00

/-- The table loaded at `KG_SP69`: the layer-3 metadata row, then the top search table. -/
theorem kro_row : ∀ i < 16, kroWords.getD i 0 = roWords.getD (48 + i) 0 := by decide +kernel
theorem kro_tab : ∀ i < 80, kroWords.getD (16 + i) 0 = msWords.getD (240 + i) 0 := by decide +kernel
theorem kro_len : kroBytes.length = 768 := by decide +kernel
theorem kro_words : ∀ i < 96, bytesToWordLE ((kroBytes.drop (8 * i)).take 8) = kroWords.getD i 0 := by decide +kernel

/-- Loading the low three bytes of the last word fills the five omitted high bytes
with zeros. The preceding complete words are identical on both sides. -/
private theorem load_short_tail (n : Nat) (xs : List (BitVec 8)) (hlen : xs.length = 8 * n)
    (s : MachineState) (p : Word) (a b c : BitVec 8) :
    s.writeBytesAsWords p (xs ++ [a, b, c]) =
      s.writeBytesAsWords p (xs ++ [a, b, c, 0, 0, 0, 0, 0]) := by
  induction n generalizing xs s p with
  | zero =>
    have h : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst xs
    simp only [List.nil_append, MachineState.writeBytesAsWords, List.take, List.drop]
    rfl
  | succ n ih =>
    obtain _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, ys⟩⟩⟩⟩⟩⟩⟩⟩ := xs <;>
      simp only [List.length_cons, List.length_nil] at hlen <;> try omega
    simp only [List.cons_append]
    rw [MachineState.writeBytesAsWords]
    symm
    rw [MachineState.writeBytesAsWords]
    symm
    exact ih ys (by omega) _ _

/-- The compact image and the reference metadata table initialize the same memory. -/
private theorem keygen_load_eq (s : MachineState) (p : Word) :
    s.writeBytesAsWords p kgPayload = s.writeBytesAsWords p kroBytes := by
  have hfull : kroBytes = kroBytes.take 760 ++ [224#8, 250#8, 220#8, 0, 0, 0, 0, 0] := by decide +kernel
  have hshort : kgPayload = kroBytes.take 760 ++ [224#8, 250#8, 220#8] := by decide +kernel
  have hlen : (kroBytes.take 760).length = 8 * 95 := by decide +kernel
  exact (congrArg (s.writeBytesAsWords p) hshort).trans
    ((load_short_tail 95 _ hlen s p 224#8 250#8 220#8).trans
      (congrArg (s.writeBytesAsWords p) hfull.symm))

theorem keygen_fold (sk : SecretKey) : initialState submission69 .keygen sk =
    ((RodInit.dataSt KG_SP69 kroBytes).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 KG_SP69) := by
  have h : initialState submission69 .keygen sk = ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase keygenImage)) kgPayload).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 (dataBase keygenImage)) := rfl
  rw [h, dataBase_keygen, keygen_load_eq]

/-- The initial state: uncompressed `kroBytes` at `dataBase = KG_SP69 = 0xfffd00`, the secret key at `0`. -/
theorem keygen_init (sk : SecretKey) : let s := initialState submission69 .keygen sk
    s.pc = 0x1000#64 ∧ s.getReg .x2 = BitVec.ofNat 64 KG_SP69 ∧ SkSeedInMem s (skSeedOf sk) ∧ MetaAt s (BitVec.ofNat 64 KG_SP69) 3 ∧
      MsTabAt s (BitVec.ofNat 64 (KG_SP69 + 128)) 3 := by
  rw [keygen_fold]
  set d := RodInit.dataSt KG_SP69 kroBytes with hd
  have m : ∀ a, ((d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 KG_SP69)).getMem a =
    (d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).getMem a := fun _ => rfl
  have hne : ∀ a : Word, 32 ≤ a.toNat → (d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).getMem a = d.getMem a := fun a h =>
    RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide) (.inr h)
  have hro : ∀ i < 96, d.getMem (BitVec.ofNat 64 (KG_SP69 + 8 * i)) = kroWords.getD i 0 := fun i hi =>
    (RodInit.load_word kroBytes i KG_SP69 initialMachine (by rw [kro_len]; decide) (by rw [kro_len]; omega)).trans (kro_words i hi)
  refine ⟨by simp only [hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl, MachineState.getReg_setReg_eq (by decide),
    ⟨(m _).trans ((RodInit.load_bytes _ 0 sk rfl (by decide) 2 (by decide)).trans (RodInit.seed_lo sk)),
      (m _).trans ((RodInit.load_bytes _ 0 sk rfl (by decide) 3 (by decide)).trans (RodInit.seed_hi sk))⟩, fun i hi => ?_, fun i hi => ?_⟩
  · rw [bv_ofNat_add, m, hne _ (by rw [bv_ofNat_toNat_of_lt (by unfold KG_SP69; omega)]; unfold KG_SP69; omega), hro i (by omega)]
    exact kro_row i hi
  · change i < 80 at hi
    rw [bv_ofNat_add, show KG_SP69 + 128 + 8 * i = KG_SP69 + 8 * (16 + i) by unfold KG_SP69; omega,
      m, hne _ (by rw [bv_ofNat_toNat_of_lt (by unfold KG_SP69; omega)]; unfold KG_SP69; omega), hro (16 + i) (by omega)]
    exact kro_tab i hi

shrincs_block kgStart0 := symRun {} (CODE_kg_start.take 1) 0x1000#64 4

/-- One instruction (`addi a5, sp, 0`), from `0x1000` to `0x1004`: `sp = a5 = KG_SP69`, with the table already in place. -/
theorem keygen_start (sk : SecretKey) : ∃ u, Steps keygenImage (initialState submission69 .keygen sk) 1 1 u ∧
    u.pc = 0x1004#64 ∧ u.getReg .x2 = BitVec.ofNat 64 KG_SP69 ∧ u.getReg .x15 = BitVec.ofNat 64 KG_SP69 ∧ SkSeedInMem u (skSeedOf sk) ∧ MetaAt u (BitVec.ofNat 64 KG_SP69) 3 ∧
      MsTabAt u (BitVec.ofNat 64 (KG_SP69 + 128)) 3 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := keygen_init sk
  have hst := symRun_sound kgStart0 (CodeAt.sub codeAt_KG_kg_start 0 1 (by decide)) (initialState submission69 .keygen sk) h1 (by simp [Result.obligs, kgStart0.res, Oblig.all])
  refine ⟨kgStart0.res.toState (initialState submission69 .keygen sk), hst, rfl, h2, ?_, h3, h4, h5⟩
  simp only [Result.toState_getReg, kgStart0.res, RegFile.get, E.eval, h2]

end ShrincsGolfCandidate.S2769.Machine
