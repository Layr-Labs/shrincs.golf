import ShrincsGolfCandidate.BigRung.M.Tree.SChildGroup
import ShrincsGolfCandidate.BigRung.Spec.Correct

namespace ShrincsGolfCandidate.BigRung.M.Tree.SCHILD

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.M.Lib
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches RegsPreserved)

abbrev keys (H : Hash) (p : Params) (n : ℕ) := (results H p.group n).map Prod.fst
abbrev records (H : Hash) (p : Params) (n : ℕ) := ((results H p.group n).map Prod.snd).flatten
def fees (p : Params) (n : ℕ) := ((List.range n).map (extra p)).sum
theorem fees_succ (p : Params) (n : ℕ) : fees p (n+1) = fees p n + extra p n := by simp [fees,List.range_succ]
theorem records_succ (H : Hash) (p : Params) (n : ℕ) : records H p (n+1) = records H p n ++ (eval H (p.group n)).2 := by
  simp [records,results_succ]
theorem records_le (H : Hash) (p : Params) (n : ℕ) : (records H p n).length ≤ 4*n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => rw [records_succ,List.length_append]; have := group_len H p n; omega

def pkQ (H : Hash) (p : Params) := packQuery (p.af 10 0) (keys H p 7)
theorem child_parts (H : Hash) (p : Params) :
    qtrace H p.child = qtrace H (batch p.group 7) ++ [pkQ H p] ∧
    (eval H p.child).1 = T128 (H (pkQ H p)) ∧ (eval H p.child).2 = records H p 7 := by
  have eq : p.child = (do let gs ← batch p.group 7; let a ← ask (packQuery (p.af 10 0) (gs.map Prod.fst));
                          pure (T128 a,(gs.map Prod.snd).flatten)) := rfl
  rw [eq]; simp only [qtrace_bind,qtrace_ask,qtrace_pure,List.append_nil,eval_bind,eval_pure,eval_ask,eval_batch,pkQ]
  repeat' constructor

theorem fee_balance (H : Hash) (p : Params) : ∀ n ≤ 7, 2*fees p n + 3*(n*p.yes.toNat) = 43*(records H p n).length := by
  have cnt (g n : ℕ) : (kept H p g n).length = n*(p.rev g).toNat := by
    induction n with
    | zero => simp [kept,results]
    | succ n ih => rw [kept_succ,List.length_append,chain_length,ih,Nat.succ_mul]
  have flag (g : Fin 7) : (p.rev g).toNat + (p.hid g).toNat = p.yes.toNat := by
    unfold Params.rev Params.hid Params.gd; rw [group_at p g]; cases ((M.Dig.UNRANK.cw p.rank).1 g) <;> cases p.yes <;>
      simp [GroupW.revealedDist,GroupW.hiddenDist,groupWOf]
  intro n; induction n with
  | zero => intro _; simp [fees,records,results]
  | succ n ih =>
    intro hn; have h := ih (by omega); have hf := flag ⟨n,by omega⟩
    change (p.rev n).toNat + (p.hid n).toNat = p.yes.toNat at hf
    rw [fees_succ,records_succ,List.length_append,(group_spec H p n).2.2,List.length_append,cnt,tailProg,trail_len,Nat.succ_mul n p.yes.toNat]
    unfold extra Params.hid at *; omega

theorem final_fees (H : Hash) (p : Params) : fees p 7 = if p.yes then 226 else 0 := by
  cases hy : p.yes with
  | false =>
    have ex : extra p = fun _ => 0 := by funext g; simp [extra,Params.rev,Params.hid,Params.gd,Params.gw,Params.which,hy,GroupW.revealedDist,GroupW.hiddenDist]
    simp [fees,ex]
  | true =>
    have len : (records H p 7).length = 11 := by
      rw [← (child_parts H p).2.2]; simpa only [Params.child,Params.which,hy,if_true,show frozen.nsig = 11 from rfl] using frozen_childSigLength H p.sk p.idx p.gc p.rank
    have h := fee_balance H p 7 (by decide); rw [hy,len] at h; simp at h ⊢; omega

structure GroupHead {image : Image} (B : Blocks image) (H : Hash) (p : Params) (s t : MachineState) (n : ℕ) : Prop where
  pc : t.pc = B.entry + (if n=7 then 340 else 36)
  gn : t.getReg .x25 = word n
  base : t.getReg .x24 = word (p.af 0 n)
  rs : t.getReg .x14 = word (p.slotAt (records H p n).length)
  rb : t.getReg .x15 = word (p.bitAt (records H p n).length)
  pack : Packed t 576 7 (keys H p n)
  header : t.getMem 576 = s.getMem 576
  src : Source p t
  regs : RegsPreserved s t groupRegs
  mem : Effect GZone p 0 (records H p n) s t

theorem groups {image : Image} (B : Blocks image) (H : Hash) (p : Params) (s : MachineState)
    (src : Source p s) (pc : s.pc = B.entry+36) (sel : s.getReg .x27 = word p.yes.toNat)
    (base : s.getReg .x24 = word (p.af 0 0)) (gn : s.getReg .x25 = 0)
    (rs : s.getReg .x14 = word p.slot) (rb : s.getReg .x15 = word p.bit) (pk : Packed s 576 7 []) :
    ∀ n ≤ 7, ∃ t, Reaches H image s t (1843*n+fees p n) (16291*n+fees p n) (qtrace H (batch p.group n)) ∧
      GroupHead B H p s t n := by
  intro n; induction n with
  | zero => intro _; exact ⟨s,Reaches.refl s,pc,gn,base,rs,rb,pk,rfl,src,fun _ _ => rfl,fun _ _ => rfl⟩
  | succ n ih =>
    intro hn; have hlt : n<7 := by omega
    obtain ⟨t,run,j⟩ := ih (by omega)
    have len : (keys H p n).length = n := by simp [results]
    obtain ⟨u,next,up,ug,ub,us,ut,pk',hdr,src',ur,um⟩ := groupOne B H p t ⟨n,hlt⟩ (records H p n).length
      (by have := records_le H p n; omega) (keys H p n) len j.pack (by simpa only [if_neg (by omega : n≠7)] using j.pc)
      j.src j.base j.gn ((j.regs _ (by decide)).trans sel) j.rs j.rb
    have count : (records H p (n+1)).length = (records H p n).length + (eval H (p.group n)).2.length := by rw [records_succ,List.length_append]
    refine ⟨u,(run.trans next).of_eq (by simp only [fees_succ,Fin.val_mk]; omega) (by simp only [fees_succ,Fin.val_mk]; omega) (batch_succ ..).symm,
      up,ug,ub,count ▸ us,count ▸ ut,?_,hdr.trans j.header,src',widen (j.regs.trans ur) (by decide), ?_⟩
    · simpa only [keys,results_succ,List.map_append,List.map_singleton] using pk'
    · rw [records_succ]; exact j.mem.join (by simpa only [Nat.zero_add] using um)

end ShrincsGolfCandidate.BigRung.M.Tree.SCHILD

#print axioms ShrincsGolfCandidate.BigRung.M.Tree.SCHILD.groups
#print axioms ShrincsGolfCandidate.BigRung.M.Tree.SCHILD.final_fees
