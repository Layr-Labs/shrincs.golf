import ShrincsGolfCandidate.BigRung.M.Ver.VTreeReveal
import ShrincsGolfCandidate.BigRung.M.Ver.VTreeDispatch

namespace ShrincsGolfCandidate.BigRung.M.Ver.VTREE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Rv (Reaches)

abbrev Row := Cover.GroupWord Spec.child
abbrev Digits := Cover.ChainTuple Spec.child

def distances (a : Digits) := List.ofFn (fun c => (a.val c : ℕ))
def revealed (w : Row) : ℕ := if w.isRight then 0 else 1
def used (w : Row) := 1+2*revealed w
def rowK (w : Row) := 49+822*revealed w+15*w.hdist
def rowC (w : Row) := 49+6885*revealed w+144*w.hdist
def storedDigit (w : Row) (i : ℕ) := match w with
  | .inl a => if h : i < 3 then (a.val ⟨i,h⟩ : ℕ) else 0
  | .inr b => if i = 3 then (b : ℕ) else 0

structure Encoded (src : MachineState) (g : ℕ) (w : Row) : Prop where
  rev : src.getByte (D (1384+g)) = byte (revealed w)
  word : ∀ i < 4, src.getByte (D (1392+4*g+i)) = byte (storedDigit w i)

def rowAct (d : Input) (g : ℕ) (w : Row) (vals : List (BitVec 129)) : Spec.Prog (BitVec 129) :=
  match w with
  | .inl a => do
    let ends ← threeActs d g (fun c => (distances a).getD c 0) (fun c => vals.getD c 0)
    let x ← Spec.ask (Spec.packQuery (Spec.wordAF 8 d.gc g d.idx) ends)
    groupAct d g 0 15 (Spec.T129 x)
  | .inr b => groupAct d g (15-b) b (vals.headD 0)

def forestActs (d : Input) (g : ℕ) (ws : List Row) (vals : List (BitVec 129)) :=
  Spec.groupsFromSig Spec.child d.idx d.gc g (ws.map Spec.groupWOf) vals

theorem forest_cons (d : Input) (g : ℕ) (w : Row) (ws : List Row) (vals : List (BitVec 129)) :
    forestActs d g (w::ws) vals = (do
      let endVal ← rowAct d g w vals
      let ends ← forestActs d (g+1) ws (vals.drop (used w))
      pure (endVal :: ends)) := by
  cases w with
  | inl a => simp only [forestActs,List.map_cons,Spec.groupWOf,Spec.groupsFromSig,rowAct,bind_assoc]; rfl
  | inr b => cases vals <;> rfl

theorem distance_at (a : Digits) {i : ℕ} (hi : i < 3) : (distances a).getD i 0 = (a.val ⟨i,hi⟩ : ℕ) := by
  simp only [distances,List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos (show i < Spec.child.s from hi),Option.getD_some]

theorem row {image : Image} (B : Blocks image) (H : Hash) (d : Input) {xs g u s} (w : Row) (vals : List (BitVec 129))
    (h : Head d xs g u s) (pc : s.pc = B.entry+80) (hg : g < 7) (hu : u+used w ≤ 22)
    (enc : Encoded d.src g w) (val : ∀ j < used w, vals.getD j 0 = value d.src d.tree (u+j)) :
    ∃ t, Reaches H image s t (rowK w) (rowC w) (Spec.qtrace H (rowAct d g w vals)) ∧
      t.pc = (if g+1 = 7 then B.entry+348 else B.entry+80) ∧ Head d (xs ++ [Spec.eval H (rowAct d g w vals)]) (g+1) (u+used w) t := by
  cases w with
  | inr b =>
    obtain ⟨j,rJ,pcJ,hj⟩ := dispatch B H d false h pc hg enc.rev
    change u+1 ≤ 22 at hu
    obtain ⟨l,rL,pcL,hl,ready⟩ := hiddenReady B H d hj pcJ (by omega) hg b.isLt (enc.word 3 (by decide))
    have v : vals.headD 0 = value d.src d.tree u := (List.headD_eq_getD).trans (val 0 (by change 0<1; decide))
    rw [← v] at ready
    have bn : (b : ℕ) < 16 := b.isLt
    obtain ⟨t,rT,pcT,ht⟩ := endGroup B H d hl pcL hg (by omega) ready
    exact ⟨t,((rJ.trans rL).trans rT).of_eq (by change _ = 49+0+15*(b:ℕ); omega)
      (by change _ = 49+0+144*(b:ℕ); omega) (by simp [rowAct]),pcT,ht⟩
  | inl a =>
    let f c := (distances a).getD c 0
    let vs c := vals.getD c 0
    obtain ⟨j,rJ,pcJ,hj⟩ := dispatch B H d true h pc hg enc.rev
    have bound (c : ℕ) (hc : c < 3) : f c < 32 := by rw [show f c = _ from distance_at a hc]; exact (a.val _).isLt
    have sum : f 0+f 1+f 2 = 31 := by
      have ha := a.property
      change (∑ i : Fin 3, (a.val i : ℕ)) = 31 at ha
      rw [Fin.sum_univ_three] at ha
      simp only [f,distance_at a (by decide : 0 < 3),distance_at a (by decide : 1 < 3),distance_at a (by decide : 2 < 3)]
      exact ha
    have words (c : ℕ) (hc : c < 3) : d.src.getByte (D (1392+4*g+c)) = byte (f c) := by
      rw [enc.word c (by omega),storedDigit,dif_pos hc]; exact congrArg byte (distance_at a hc).symm
    obtain ⟨l,rL,pcL,hl,pack⟩ := three B H d f vs hj pcJ hu hg bound sum words val
    have len : (Spec.eval H (threeActs d g f vs)).length = 3 := by simp [threeActs]
    obtain ⟨k,rK,pcK,hk,ready⟩ := gbHash B H d _ hl pcL hg pack len
    obtain ⟨t,rT,pcT,ht⟩ := endGroup B H d hk pcK hg (by decide) ready
    refine ⟨t,(((rJ.trans rL).trans rK).trans rT).of_eq rfl rfl ?_,pcT,?_⟩
    · simp only [rowAct,f,vs,Spec.qtrace_bind,Spec.qtrace_ask,Spec.eval_ask,List.nil_append,List.append_assoc,List.singleton_append]
    · simpa only [rowAct,Spec.eval_bind,Spec.eval_ask,f,vs,show used (.inl a) = 3 from rfl] using ht

end ShrincsGolfCandidate.BigRung.M.Ver.VTREE

#print axioms ShrincsGolfCandidate.BigRung.M.Ver.VTREE.row
