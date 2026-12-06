import ShrincsGolfCandidate.Caps2833.Security.AuditHtTags

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.PublicFlow
open ShrincsGolf OracleComp OracleSpec Signer Forest AuditTags
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
noncomputable section
open private fold_ok from ShrincsGolfCandidate.Caps2833.Security.AuditHtTags
private theorem fq (pos tag a b:Nat) (top:Bool) (mul:tag%4=0):Safe (Signer.ask (nodeQuery pos tag a b top)):=AuditTags.ask _ (AuditTags.node _ _ _ _ _ mul)
private theorem fc (pos tag shift a b n:Nat) (ht:tag%4=0) (hs:shift=24∨shift=28):Safe (chainM Signer.ask pos tag shift a b n):=by
 induction n generalizing a b with
 | zero=>trivial
 | succ n ih=>rw [chainM];exact AuditTags.bind (fq _ _ _ _ _ (by rcases hs with rfl|rfl <;>omega)) (fun _=>ih ..)
private theorem open' (pos tag shift n node : Nat) (s : Option (Nat×Nat)) (ht:tag%4=0) (hs:shift=24∨shift=28) :
 Safe (chainOpen Signer.ask pos tag shift n node s) :=by
 cases s with
 | none=>exact AuditTags.bind (fc _ _ _ _ _ _ ht hs) (fun _=>trivial)
 | some z=>rcases z with ⟨i,k⟩;exact AuditTags.bind (fc _ _ _ _ _ _ ht hs) (fun _=>AuditTags.bind (fc _ _ _ _ _ _ ht hs) (fun _=>trivial))
private theorem forestTree (d : Decoded) (r : Fin 12) (ow : Nat) (next guards : Array Nat) (n i : Nat) :
    Safe (treeM Signer.ask d r ow next guards n i) := by
  induction n generalizing i with
  | zero=>
    rw [treeM]
    by_cases h : guarded r=true
    · simp only [h,if_true]
      exact AuditTags.bind (open' _ _ _ _ _ _ (by omega) (by decide)) (fun _=>AuditTags.bind (fq _ _ _ _ _ (by omega)) (fun _=>trivial))
    · simp only [h,if_false,pure_bind]
      exact AuditTags.bind (fq _ _ _ _ _ (by omega)) (fun _=>trivial)
  | succ n ih=>
    rw [treeM]
    apply AuditTags.bind (ih _);rintro ⟨a,save⟩
    apply AuditTags.bind
    · apply AuditTags.bind (open' _ _ _ _ _ _ (by omega) (by decide));rintro ⟨_,_⟩;trivial
    · rintro ⟨b,more⟩
      apply AuditTags.bind (ih _);rintro ⟨c,seen⟩
      apply AuditTags.bind
      · apply AuditTags.bind (open' _ _ _ _ _ _ (by omega) (by decide));rintro ⟨_,_⟩;trivial
      · rintro ⟨e,rest⟩;exact AuditTags.bind (fq _ _ _ _ _ (by omega)) (fun _=>trivial)

private theorem row (gs:Labelled.Guards) (d:Decoded) (st:Array Nat×Saved) (r:Fin 12):Safe (Labelled.row gs d st r):=by
 unfold Labelled.row;apply fold_ok;intro acc i
 exact AuditTags.bind (forestTree ..) (fun _=>trivial)
private theorem top (d : Decoded) (j : Nat) (row : Array Nat) (save : Saved) (n : Nat) :
    Safe (topBuild Signer.ask d j row save n) := by
  induction n generalizing j row save with
  | zero=>trivial
  | succ n ih=>
    rw [topBuild];apply AuditTags.bind
    · apply fold_ok;intro acc i;exact AuditTags.bind (fq _ _ _ _ _ (by omega)) (fun _=>trivial)
    · rintro ⟨next,last⟩;dsimp only;split <;> first | trivial | apply ih

private theorem search (msg : Message) (s i n : Nat) : Safe (seekSalt Signer.ask msg s i n) := by
  induction n generalizing i with
  | zero=>trivial
  | succ n ih=>rw [seekSalt];apply AuditTags.bind (AuditTags.ask _ (AuditTags.message ..));intro x;split <;> first | trivial | apply ih

theorem forest (seed:BitVec 256) (gs:Labelled.Guards) (msg : Message) : Safe (Labelled.forest seed gs msg) := by
  unfold Labelled.forest
  apply AuditTags.bind (search ..)
  rintro (none|⟨salt,k,d⟩)
  · trivial
  · apply AuditTags.bind
    · apply fold_ok;intro acc r;exact row .. 
    · rintro ⟨roots,inner⟩
      apply AuditTags.bind (top ..);rintro ⟨root,openings⟩;trivial

theorem sign (seeds:JointCells.Seeds) (f:F5Caps2833.PublicOracle.Family) (msg : Message) : Safe (Labelled.signer seeds f msg) := by
  unfold Labelled.signer
  apply AuditTags.bind (forest ..)
  rintro (_|f)
  · trivial
  · exact AuditTags.bind (ht ..) (fun _=>trivial)

theorem key (f:F5Caps2833.PublicOracle.Family):Safe (Labelled.publicKey f):=AuditTags.bind (tree ..) (fun _=>trivial)
#print axioms sign
#print axioms key
end
end ShrincsGolfCandidate.Caps2833.Security.PublicFlow
