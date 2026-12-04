import ShrincsGolfCandidate.ShrincsSecurityClimbQueries
/-! Identify the exact two child inputs in every call along an honest Merkle opening. -/
namespace ShrincsGolfCandidate.ShrincsSecurityCanonicalClimb
open PerfectMerkleTree ShrincsSecurityClimbQueries ShrincsMerkleClimbLoop
variable {Y : Type}

private theorem run_cons (hash : Nat → Nat → Y → Y → Y) (s : Y) (path : List Y) (level i : Nat) (v : Y) :
    run hash (s::path) level i v = run hash path (level+1) (i/2) (eval hash (step level i v s)) := by
  simp only [run,step]; split <;> rfl

private theorem snoc (hash : Nat → Nat → Y → Y → Y) (path : List Y) (s : Y) (level i : Nat) (v : Y) :
    calls hash (path++[s]) level i v = calls hash path level i v ++
      [step (level+path.length) (i/2^path.length) (run hash path level i v) s] := by
  induction path generalizing level i v with
  | nil => simp only [List.nil_append,List.length_nil,Nat.pow_zero,Nat.div_one,Nat.add_zero,run,calls]
  | cons a as ih =>
    simp only [List.cons_append,calls,List.length_cons,run_cons,List.cons.injEq,true_and]
    rw [ih]
    simp only [Nat.pow_succ',Nat.div_div_eq_div_mul]
    congr 3 <;> omega

def canonical (leaf : Nat → Y) (hash : Nat → Nat → Y → Y → Y) (idx h : Nat) : Call Y :=
  let i := idx/2^(h+1)
  ⟨h+1,i,merkleRoot leaf hash h (2*i),merkleRoot leaf hash h (2*i+1)⟩

private theorem last (leaf : Nat → Y) (hash : Nat → Nat → Y → Y → Y) (idx h : Nat) :
    step h (idx/2^h) (merkleRoot leaf hash h (idx/2^h)) (merkleRoot leaf hash h (sibling (idx/2^h))) = canonical leaf hash idx h := by
  have di : idx/2^(h+1) = (idx/2^h)/2 := by rw [Nat.pow_succ,Nat.div_div_eq_div_mul]
  simp only [step,canonical,sibling,di]
  by_cases he : idx/2^h%2=0
  · rw [if_pos he,if_pos he]; rw [show 2*((idx/2^h)/2) = idx/2^h by omega]
  · rw [if_neg he,if_neg he]; rw [show 2*((idx/2^h)/2)+1 = idx/2^h by omega, show 2*((idx/2^h)/2) = idx/2^h-1 by omega]

theorem member (leaf : Nat → Y) (hash : Nat → Nat → Y → Y → Y) (idx z : Nat) (q : Call Y)
    (hq : q ∈ calls hash (authPath leaf hash idx z) 0 idx (leaf idx)) : ∃ h, h<z ∧ q=canonical leaf hash idx h := by
  induction z with
  | zero => change q ∈ [] at hq; exact False.elim (List.not_mem_nil hq)
  | succ z ih =>
    rw [authPath_succ,snoc,authPath_length,Nat.zero_add,run_eq_climb,climb_authPath,last,List.mem_append] at hq
    rcases hq with hq | hq
    · obtain ⟨p,hp,eq⟩ := ih hq; exact ⟨p,Nat.lt_succ_of_lt hp,eq⟩
    · exact ⟨z,Nat.lt_succ_self _,List.mem_singleton.mp hq⟩
end ShrincsGolfCandidate.ShrincsSecurityCanonicalClimb
#print axioms ShrincsGolfCandidate.ShrincsSecurityCanonicalClimb.member
