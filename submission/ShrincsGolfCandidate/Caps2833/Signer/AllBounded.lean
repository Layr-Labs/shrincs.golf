import ShrincsGolfCandidate.Caps2833.Signer.Bounded

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.Bounds
open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.F5_2871.Spec Forest
set_option autoImplicit false
set_option maxHeartbeats 1300000
open private ask_ok fold_ok from ShrincsGolfCandidate.Caps2833.Signer.Bounded

private theorem fq (pos tag a b : Nat) (m : Bool) : AllQueriesBounded (ask (nodeQuery pos tag a b m)) :=
  ask_ok _ (by cases m <;> exact (by decide : 0<6))

private theorem fc (pos tag shift a b n : Nat) : AllQueriesBounded (chainM ask pos tag shift a b n) := by
  induction n generalizing a b with
  | zero=>trivial
  | succ n ih=>rw [chainM];exact allQueriesBounded_bind (fq ..) (fun _=>ih ..)

private theorem open' (pos tag shift n node : Nat) (s : Option (Nat×Nat)) :
    AllQueriesBounded (chainOpen ask pos tag shift n node s) := by
  cases s with
  | none=>exact allQueriesBounded_bind (fc ..) (fun _=>trivial)
  | some z=>rcases z with ⟨i,k⟩;exact allQueriesBounded_bind (fc ..) (fun _=>allQueriesBounded_bind (fc ..) (fun _=>trivial))

private theorem guard (sk : SecretKey) (d : Decoded) (r : Fin 12) : AllQueriesBounded (guardTape ask sk d r) := by
  unfold guardTape
  split
  · trivial
  · apply fold_ok
    intro start g
    apply allQueriesBounded_bind
    · apply fold_ok;intro vs j;exact allQueriesBounded_bind (ask_ok _ (by decide : 0<6)) (fun _=>trivial)
    · intro _;trivial

private theorem forestTree (d : Decoded) (r : Fin 12) (ow : Nat) (next guards : Array Nat) (n i : Nat) :
    AllQueriesBounded (treeM ask d r ow next guards n i) := by
  induction n generalizing i with
  | zero=>
    rw [treeM]
    by_cases h : guarded r=true
    · simp only [h,if_true]
      exact allQueriesBounded_bind (open' ..) (fun _=>allQueriesBounded_bind (fq ..) (fun _=>trivial))
    · simp only [h,if_false,pure_bind]
      exact allQueriesBounded_bind (fq ..) (fun _=>trivial)
  | succ n ih=>
    rw [treeM]
    apply allQueriesBounded_bind (ih _);rintro ⟨a,save⟩
    apply allQueriesBounded_bind
    · apply allQueriesBounded_bind (open' ..);rintro ⟨_,_⟩;trivial
    · rintro ⟨b,more⟩
      apply allQueriesBounded_bind (ih _);rintro ⟨c,seen⟩
      apply allQueriesBounded_bind
      · apply allQueriesBounded_bind (open' ..);rintro ⟨_,_⟩;trivial
      · rintro ⟨e,rest⟩;exact allQueriesBounded_bind (fq ..) (fun _=>trivial)

private theorem row (sk : SecretKey) (d : Decoded) (s : Array Nat×Saved) (r : Fin 12) :
    AllQueriesBounded (signRow ask sk d s r) := by
  unfold signRow;apply allQueriesBounded_bind (guard ..);intro a
  apply fold_ok;intro acc i
  apply allQueriesBounded_bind (forestTree ..);rintro ⟨x,o⟩;trivial

private theorem top (d : Decoded) (j : Nat) (row : Array Nat) (save : Saved) (n : Nat) :
    AllQueriesBounded (topBuild ask d j row save n) := by
  induction n generalizing j row save with
  | zero=>trivial
  | succ n ih=>
    rw [topBuild];apply allQueriesBounded_bind
    · apply fold_ok;intro acc i;exact allQueriesBounded_bind (fq ..) (fun _=>trivial)
    · rintro ⟨next,last⟩;dsimp only;split <;> first | trivial | apply ih

private theorem search (msg : Message) (s i n : Nat) : AllQueriesBounded (seekSalt ask msg s i n) := by
  induction n generalizing i with
  | zero=>trivial
  | succ n ih=>rw [seekSalt];apply allQueriesBounded_bind (ask_ok _ (by decide : 0<6));intro x;split <;> first | trivial | apply ih

theorem forest (sk : SecretKey) (msg : Message) : AllQueriesBounded (signM sk msg) := by
  unfold signM signWith
  apply allQueriesBounded_bind (ask_ok _ (by decide : 0<6))
  intro seed;apply allQueriesBounded_bind (search ..)
  rintro (none|⟨salt,k,d⟩)
  · trivial
  · apply allQueriesBounded_bind
    · apply fold_ok;intro acc r;exact row .. 
    · rintro ⟨roots,inner⟩
      apply allQueriesBounded_bind (top ..);rintro ⟨root,openings⟩;trivial

theorem sign (sk : SecretKey) (msg : Message) : AllQueriesBounded (signProgram sk msg) := by
  apply allQueriesBounded_bind (forest ..)
  rintro (_|f)
  · trivial
  · exact allQueriesBounded_bind (ht ..) (fun _=>trivial)

#print axioms forest
#print axioms sign
end ShrincsGolfCandidate.Caps2833.Signer.Bounds
