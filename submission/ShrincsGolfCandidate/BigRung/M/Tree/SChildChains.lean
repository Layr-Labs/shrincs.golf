import ShrincsGolfCandidate.BigRung.M.Tree.SChildChain

namespace ShrincsGolfCandidate.BigRung.M.Tree.SCHILD

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches RegsPreserved)

def batch {α : Type} (f : ℕ → Prog α) (n : ℕ) := (List.range n).mapM f
def results {α : Type} (H : Hash) (f : ℕ → Prog α) (n : ℕ) := (List.range n).map fun j => eval H (f j)
theorem batch_succ {α : Type} (H : Hash) (f : ℕ → Prog α) (n : ℕ) :
    qtrace H (batch f (n+1)) = qtrace H (batch f n) ++ qtrace H (f n) := by simp [batch,qtrace_mapM,List.range_succ]
theorem results_succ {α : Type} (H : Hash) (f : ℕ → Prog α) (n : ℕ) :
    results H f (n+1) = results H f n ++ [eval H (f n)] := by simp [results,List.range_succ]
theorem results_len {α : Type} (H : Hash) (f : ℕ → Prog α) (n : ℕ) : (results H f n).length = n := by simp [results]
theorem eval_batch {α : Type} (H : Hash) (f : ℕ → Prog α) (n : ℕ) : eval H (batch f n) = results H f n := eval_mapM ..

abbrev ends (H : Hash) (p : Params) (g n : ℕ) := (results H (p.chain g) n).map Prod.fst
abbrev kept (H : Hash) (p : Params) (g n : ℕ) := (results H (p.chain g) n).filterMap Prod.snd
theorem kept_le (H : Hash) (p : Params) (g n : ℕ) : (kept H p g n).length ≤ n :=
  (List.length_filterMap_le ..).trans_eq (results_len ..)
theorem kept_succ (H : Hash) (p : Params) (g n : ℕ) :
    kept H p g (n+1) = kept H p g n ++ (eval H (p.chain g n)).2.toList := by
  unfold kept; rw [results_succ,List.filterMap_append]; congr 1

structure ChainHead {image : Image} (B : Blocks image) (H : Hash) (p : Params) (g i n : ℕ) (s t : MachineState) : Prop where
  pc : t.pc = B.entry + (if n=3 then 180 else 52)
  cn : t.getReg .x26 = word n
  rs : t.getReg .x14 = word (p.slotAt (i+(kept H p g n).length))
  rb : t.getReg .x15 = word (p.bitAt (i+(kept H p g n).length))
  pack : Packed t 512 3 (ends H p g n)
  src : Source p t
  regs : RegsPreserved s t chainRegs
  mem : Effect CZone p i (kept H p g n) s t

theorem chains {image : Image} (B : Blocks image) (H : Hash) (p : Params) (s : MachineState) (g : Fin 7) (i : ℕ)
    (hi : i+3 ≤ 28) (src : Source p s) (pc : s.pc = B.entry + 52) (cn : s.getReg .x26 = 0)
    (gn : s.getReg .x25 = word g) (base : s.getReg .x24 = word (p.af 0 g)) (flag : s.getReg .x16 = word (p.rev g).toNat)
    (rs : s.getReg .x14 = word (p.slotAt i)) (rb : s.getReg .x15 = word (p.bitAt i)) (pk : Packed s 512 3 []) :
    ∀ n ≤ 3, ∃ t, Reaches H image s t (n*(521+21*(p.rev g).toNat)) (n*(4649+21*(p.rev g).toNat))
        (qtrace H (batch (p.chain g) n)) ∧ ChainHead B H p g i n s t := by
  intro n; induction n with
  | zero => intro _; exact ⟨s,(Reaches.refl s).of_eq (Nat.zero_mul _).symm (Nat.zero_mul _).symm rfl,pc,cn,rs,rb,pk,src,fun _ _ => rfl,fun _ _ => rfl⟩
  | succ n ih =>
    intro bound
    have hn : n < 3 := by omega
    obtain ⟨t,run,inv⟩ := ih (by omega)
    let c : Fin 3 := ⟨n,hn⟩
    have hlen : (ends H p g n).length = n := by simp [results]
    obtain ⟨u,next,up,uc,us,ub,pk',src',ur,um⟩ := chainOne B H p t g c (i+(kept H p g n).length)
      (by have := kept_le H p g n; omega) (ends H p g n) hlen inv.src
      (by simpa only [if_neg (by omega : n ≠ 3)] using inv.pc) inv.cn
      ((inv.regs _ (by decide)).trans gn) ((inv.regs _ (by decide)).trans base) ((inv.regs _ (by decide)).trans flag)
      inv.rs inv.rb inv.pack
    have count : i+(kept H p g (n+1)).length = (i+(kept H p g n).length)+(p.rev g).toNat := by
      rw [kept_succ,List.length_append,chain_length]; omega
    refine ⟨u,(run.trans next).of_eq (Nat.succ_mul ..).symm (Nat.succ_mul ..).symm (batch_succ ..).symm,
      up,uc,count ▸ us,count ▸ ub,?_,src',widen (inv.regs.trans ur) (by decide), ?_⟩
    · simpa only [ends,results_succ,List.map_append,List.map_singleton] using pk'
    · rw [kept_succ]; exact inv.mem.join um

end ShrincsGolfCandidate.BigRung.M.Tree.SCHILD

#print axioms ShrincsGolfCandidate.BigRung.M.Tree.SCHILD.chains
