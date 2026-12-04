import ShrincsGolfCandidate.ShrincsMerkleClimbLoop
/-! A colliding Merkle opening identifies the exact pair on each leaf-first verification path. -/
namespace ShrincsGolfCandidate.ShrincsSecurityClimbQueries
open PerfectMerkleTree ShrincsMerkleClimbLoop
variable {Y : Type}

structure Call (Y : Type) where
  height : Nat
  index : Nat
  left : Y
  right : Y
  deriving DecidableEq

def step (level idx : Nat) (value sibling : Y) : Call Y :=
  if idx % 2 = 0 then ⟨level+1,idx/2,value,sibling⟩ else ⟨level+1,idx/2,sibling,value⟩

def eval (hash : Nat → Nat → Y → Y → Y) (q : Call Y) := hash q.height q.index q.left q.right

def calls (hash : Nat → Nat → Y → Y → Y) : List Y → Nat → Nat → Y → List (Call Y)
  | [],_,_,_ => []
  | sib::path,level,idx,value => let q := step level idx value sib; q :: calls hash path (level+1) (idx/2) (eval hash q)

private theorem run_step (hash : Nat → Nat → Y → Y → Y) (sib : Y) (path : List Y) (level idx : Nat) (x : Y) :
    run hash (sib::path) level idx x = run hash path (level+1) (idx/2) (eval hash (step level idx x sib)) := by
  simp only [run,step]; split <;> rfl

private theorem step_ne (level idx : Nat) (x y a b : Y) (h : x ≠ y ∨ a ≠ b) : step level idx x a ≠ step level idx y b := by
  simp only [step]
  split <;> intro hh <;> cases hh <;> simp_all

def Collision (hash : Nat → Nat → Y → Y → Y) (xs ys : List (Call Y)) : Prop :=
  ∃ q ∈ xs, ∃ t ∈ ys, q.height = t.height ∧ q.index = t.index ∧ q ≠ t ∧ eval hash q = eval hash t

private theorem prepend (hash : Nat → Nat → Y → Y → Y) (q t : Call Y) (xs ys : List (Call Y)) (h : Collision hash xs ys) :
    Collision hash (q::xs) (t::ys) := by
  obtain ⟨a,ha,b,hb,hrest⟩ := h
  exact ⟨a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb,hrest⟩

theorem extract (hash : Nat → Nat → Y → Y → Y) (path path' : List Y) (level idx : Nat) (x y : Y)
    (lengths : path.length = path'.length) (different : (x,path) ≠ (y,path'))
    (roots : run hash path level idx x = run hash path' level idx y) :
    Collision hash (calls hash path level idx x) (calls hash path' level idx y) := by
  induction path generalizing path' level idx x y with
  | nil =>
    have hz : path' = [] := List.length_eq_zero_iff.mp lengths.symm
    subst path'
    exact False.elim (different (congrArg (fun v => (v,([] : List Y))) roots))
  | cons a as ih =>
    cases path' with
    | nil => simp at lengths
    | cons b bs =>
      let q := step level idx x a
      let t := step level idx y b
      simp only [run_step] at roots
      have len : as.length = bs.length := Nat.succ.inj lengths
      by_cases hh : (eval hash q,as) = (eval hash t,bs)
      · have suffix : as = bs := congrArg Prod.snd hh
        have ne : x ≠ y ∨ a ≠ b := by
          by_contra h
          push_neg at h
          exact different (by rw [h.1,h.2,suffix])
        have loc : q.height = t.height ∧ q.index = t.index := by dsimp [q,t,step]; split <;> exact ⟨rfl,rfl⟩
        exact ⟨q,List.mem_cons_self,t,List.mem_cons_self,loc.1,loc.2,step_ne _ _ _ _ _ _ ne,congrArg Prod.fst hh⟩
      · exact prepend hash q t _ _ (ih bs (level+1) (idx/2) _ _ len hh roots)

theorem opening (hash : Nat → Nat → Y → Y → Y) (idx : Nat) (x y : Y) (path path' : List Y)
    (lengths : path.length = path'.length) (different : (x,path) ≠ (y,path'))
    (roots : climb hash idx x path = climb hash idx y path') :
    Collision hash (calls hash path 0 idx x) (calls hash path' 0 idx y) := by
  apply extract hash path path' 0 idx x y lengths different
  simpa only [run_eq_climb] using roots
end ShrincsGolfCandidate.ShrincsSecurityClimbQueries
#print axioms ShrincsGolfCandidate.ShrincsSecurityClimbQueries.opening
