import ShrincsGolfCandidate.Bgs4.Machine.RvPath
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthRegion
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv

/-- Compute the range of fetched PCs along a fixed-control symbolic path. -/
def within (lo hi : Nat) (cfg : Config) (image : Image) (stop : Word) :
    Nat → Word → SymState → Bool
  | 0, _, _ => true
  | fuel+1, pc, state =>
    if pc=stop then true else
    if lo ≤ pc.toNat ∧ pc.toNat < hi then
      match fetch image (initialMachine.setPC pc) with
      | none => false
      | some i =>
        if isEcall i then true else
        match classify i with
        | none => false
        | some m =>
          match symMicro cfg pc state m with
          | none => false
          | some (s,c) =>
            match literalNext pc c with
            | none => false
            | some p => within lo hi cfg image stop fuel p s
    else false

theorem transfer (lo hi : Nat) (cfg : Config) (a b : Image) (stop : Word)
    (fetches : ∀ pc : Word, lo ≤ pc.toNat ∧ pc.toNat < hi →
      fetch a (initialMachine.setPC pc) = fetch b (initialMachine.setPC pc)) :
    ∀ fuel pc state, within lo hi cfg a stop fuel pc state = true →
      pathRun cfg a stop fuel pc state = pathRun cfg b stop fuel pc state := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ n ih =>
    intro pc st ok
    by_cases atEnd : pc=stop
    · simp [pathRun,atEnd]
    by_cases inside : lo ≤ pc.toNat ∧ pc.toNat < hi
    · simp only [within,if_neg atEnd,if_pos inside] at ok
      simp only [pathRun,if_neg atEnd,←fetches pc inside]
      split at ok <;> simp_all only [Bool.false_eq_true]
      rename_i i h
      split at ok
      · rename_i yes
        simp only [yes,if_true]
      · rename_i no
        split at ok <;> try contradiction
        rename_i m hm
        split at ok <;> try contradiction
        rename_i s c hp
        split at ok <;> try contradiction
        rename_i p hn
        simp only [no,Bool.false_eq_true,if_false,hm,hp,hn,ih p s ok]
    · simp [within,atEnd,inside] at ok

theorem fetch_of_words {lo hi : Nat} {a b : Image}
    (words : ∀ i : Nat, lo ≤ 0x1000+4*i → 0x1000+4*i<hi → a.code[i]?=b.code[i]?) :
    ∀ pc : Word, lo ≤ pc.toNat ∧ pc.toNat < hi →
      fetch a (initialMachine.setPC pc) = fetch b (initialMachine.setPC pc) := by
  intro pc hin
  unfold fetch
  change (if 0x1000≤pc.toNat ∧ pc.toNat%4=0 then _ else _) =
    (if 0x1000≤pc.toNat ∧ pc.toNat%4=0 then _ else _)
  split
  · rename_i h
    have hp := words ((pc.toNat-0x1000)/4) (by omega) (by omega)
    change (match a.code[(pc.toNat-0x1000)/4]? with | some w => decodeInstruction w | none => none) = _
    rw [hp]
    rfl
  · rfl

end ShrincsGolfCandidate.Bgs4.Machine.WidthRegion
