import ShrincsGolfCandidate.ShrincsSecurityCanonicalClimb
import ShrincsGolfCandidate.ShrincsSecurityQueryPath
/-! The effectful Merkle verifier issues every hash in its computed leaf-first path. -/
namespace ShrincsGolfCandidate.ShrincsSecurityClimbProgram
open BinaryTree AddressedMerkleTree PerfectMerkleTree OracleComp ShrincsSecurityClimbQueries ShrincsMerkleClimbLoop ShrincsSecurityQueryPath
variable {Y : Type}
set_option maxRecDepth 16384

private theorem eq_height {m : Type → Type} [Monad m] (H : Nat → Nat → Y → Y → m Y) (i : Nat) (x : Y) (a : List Y) (h : Nat) (hh : a.length=h) :
    climbM H i x a = getPutativeRootAddressedM (fun b : SkeletonInternalIndex (Skeleton.perfect h) => H (b.natAddr (i/2^h)).height (b.natAddr (i/2^h)).index)
      (SkeletonLeafIndex.ofNat h i) x ⟨a.reverse,by simp [hh]⟩ := by subst h; rfl

private theorem ix {m : Type → Type} [Monad m] {s : Skeleton} (H : SkeletonInternalIndex s → Y → Y → m Y) (i j : SkeletonLeafIndex s)
    (x : Y) (a : List Y) (hi : a.length=i.depth) (hj : a.length=j.depth) (he : i=j) :
    getPutativeRootAddressedM H i x ⟨a,hi⟩ = getPutativeRootAddressedM H j x ⟨a,hj⟩ := by cases he; rfl

theorem climb_snocM {m : Type → Type} [Monad m] (H : Nat → Nat → Y → Y → m Y) (i : Nat) (x b : Y) (a : List Y) :
    climbM H i x (a++[b]) = (climbM H i x a >>= fun v => if i/2^a.length%2=0 then H (a.length+1) (i/2^(a.length+1)) v b else H (a.length+1) (i/2^(a.length+1)) b v) := by
  have di : i/2^(a.length+1) = i/2^a.length/2 := by rw [Nat.pow_succ,Nat.div_div_eq_div_mul]
  rw [eq_height H i x (a++[b]) (a.length+1) (by simp)]
  by_cases he : i/2^a.length%2=0
  · have hl : SkeletonLeafIndex.ofNat (a.length+1) i = .ofLeft (SkeletonLeafIndex.ofNat a.length i) := if_pos he
    have hp : 2*(i/2^(a.length+1))=i/2^a.length := by rw [di]; omega
    trans getPutativeRootAddressedM (fun c : SkeletonInternalIndex (Skeleton.perfect (a.length+1)) => H (c.natAddr (i/2^(a.length+1))).height (c.natAddr (i/2^(a.length+1))).index)
      (.ofLeft (SkeletonLeafIndex.ofNat a.length i)) x ⟨(a++[b]).reverse,by simp [SkeletonLeafIndex.depth]⟩
    · exact ix _ _ _ _ _ _ _ hl
    simp only [getPutativeRootAddressedM,SkeletonInternalIndex.natAddr,hp,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,he,↓reduceIte,climbM]; rfl
  · have hl : SkeletonLeafIndex.ofNat (a.length+1) i = .ofRight (SkeletonLeafIndex.ofNat a.length i) := if_neg he
    have hp : 2*(i/2^(a.length+1))+1=i/2^a.length := by rw [di]; omega
    trans getPutativeRootAddressedM (fun c : SkeletonInternalIndex (Skeleton.perfect (a.length+1)) => H (c.natAddr (i/2^(a.length+1))).height (c.natAddr (i/2^(a.length+1))).index)
      (.ofRight (SkeletonLeafIndex.ofNat a.length i)) x ⟨(a++[b]).reverse,by simp [SkeletonLeafIndex.depth]⟩
    · exact ix _ _ _ _ _ _ _ hl
    simp only [getPutativeRootAddressedM,SkeletonInternalIndex.natAddr,hp,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,he,↓reduceIte,climbM]; rfl

private theorem run_cons (H : Nat → Nat → Y → Y → Y) (s : Y) (p : List Y) (l i : Nat) (v : Y) :
    run H (s::p) l i v = run H p (l+1) (i/2) (eval H (step l i v s)) := by simp only [run,step]; split <;> rfl
private theorem calls_snoc (H : Nat → Nat → Y → Y → Y) (p : List Y) (s : Y) (l i : Nat) (v : Y) :
    calls H (p++[s]) l i v = calls H p l i v ++ [step (l+p.length) (i/2^p.length) (run H p l i v) s] := by
  induction p generalizing l i v with
  | nil => simp only [List.nil_append,List.length_nil,Nat.pow_zero,Nat.div_one,Nat.add_zero,run,calls]
  | cons a as ih => simp only [List.cons_append,calls,List.length_cons,run_cons,List.cons.injEq,true_and]; rw [ih]; simp only [Nat.pow_succ',Nat.div_div_eq_div_mul]; congr 3; omega

theorem reached {ι : Type} {spec : OracleSpec ι} (ans : QueryImpl spec Id) (H : Nat → Nat → Y → Y → OracleComp spec Y)
    (i : Nat) (x : Y) (a : List Y) (c : Call Y) (q : ι) (hc : c ∈ calls (fun h j l r => evalWithAnswerFn ans (H h j l r)) a 0 i x)
    (hq : q ∈ path ans (H c.height c.index c.left c.right)) : q ∈ path ans (climbM H i x a) := by
  induction a using List.reverseRecOn with
  | nil => change c ∈ [] at hc; exact False.elim (List.not_mem_nil hc)
  | append_singleton as b ih =>
    rw [calls_snoc,List.mem_append] at hc
    rw [climb_snocM,bind_path,List.mem_append]
    rcases hc with hc | hc
    · exact Or.inl (ih hc)
    · have he := List.mem_singleton.mp hc
      subst c; right
      rw [show evalWithAnswerFn ans (climbM H i x as) = climb (fun h j l r => evalWithAnswerFn ans (H h j l r)) i x as from simulateQ_climbM ans H i x as]
      simp only [Nat.zero_add,step,run_eq_climb] at hq
      split <;> rename_i he <;> simpa only [he,↓reduceIte,Nat.pow_succ,Nat.div_div_eq_div_mul] using hq
end ShrincsGolfCandidate.ShrincsSecurityClimbProgram
#print axioms ShrincsGolfCandidate.ShrincsSecurityClimbProgram.reached
