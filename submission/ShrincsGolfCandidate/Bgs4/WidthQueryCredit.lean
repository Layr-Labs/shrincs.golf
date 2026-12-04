import ShrincsGolfCandidate.Bgs4.WidthPublic

namespace ShrincsGolfCandidate.Bgs4.WidthQueryCredit
open ShrincsGolf OracleComp OracleSpec Wire Scheme Security.FiniteTable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
-- The two subtrees each contribute their own pair-seed requests, independent of the saved path.
private theorem owner (h : Hash) (sk : BitVec 128) (pos layer id : Nat) (roots : Option (List Node))
    (leaf : Option Nat) (cw : Option Codebook.BgsDigits) :
    ∀ k b, 2^k ≤ calls h (bgsOwnerSubtreeM sk pos layer id roots leaf cw k b) := by
  intro k
  induction k with
  | zero =>
    intro b
    simp only [bgsOwnerSubtreeM, calls_bind,calls_hQuery,pow_zero]
    omega
  | succ k ih =>
    intro b
    simp only [bgsOwnerSubtreeM, calls_bind,pow_succ]
    have hL := ih (2*b)
    have hR := ih (2*b+1)
    omega

private theorem owners (h : Hash) (sk : BitVec 128) (pos l : Nat) (rt : Option (List Node))
    (id lf : Nat) (cw : Codebook.BgsDigits) : ∀ n rs ns, 32*n ≤
    calls h (bgsBuildLayerOwnersM sk pos l rt id lf cw n rs ns) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro rs ns
    simp only [bgsBuildLayerOwnersM,calls_bind,bgsOwnerTreeM, Nat.mul_succ]
    have h1 := owner h sk pos l (BGS_T-(n+1)) rt (if BGS_T-(n+1)=id then some lf else none)
      (if BGS_T-(n+1)=id then some cw else none) 5 0
    rw [Nat.add_comm (32*n) 32]
    exact Nat.add_le_add h1 (ih _ _)

private theorem forestLayers (h : Hash) (sk : BitVec 128) (gd : Codebook.GoodDigest) :
    ∀ n rs saved, 2048*n ≤ calls h (bgsSignLayersM sk gd n rs saved) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro rs saved
    simp only [bgsSignLayersM,calls_bind,Nat.mul_succ]
    generalize ht : bgsBuildLayerOwnersM _ _ _ _ _ _ _ _ _ _ = t
    obtain ⟨roots,ns⟩ := evalWithAnswerFn h t
    have hfirst : 2048 ≤ calls h t := by
      rw [←ht]
      exact owners _ _ _ _ _ _ _ _ BGS_T _ _
    dsimp only
    exact Nat.le_trans (by omega : 2048*n+2048≤2048+2048*n) (Nat.add_le_add hfirst (ih ..))

theorem forest (h : Hash) (sk : BitVec 128) (gd : Codebook.GoodDigest) :
    16384 ≤ calls h (bgsSignFtsM sk gd) := by
  rw [bgsSignFtsM,calls_bind]
  exact (forestLayers h sk gd BGS_R none []).trans (Nat.le_add_right _ _)

private theorem chain (h : Hash) (l tr lf ci : Nat) : ∀ n start nd,
    calls h (chainM l tr lf ci start n nd)=n := by
  intro n
  induction n with
  | zero => intros;simp [chainM]
  | succ n ih => intros;simp only [chainM,calls_bind,calls_hQuery,ih];omega

private theorem leaf (h : Hash) (sk : BitVec 128) (lf : Nat) :
    79 ≤ calls h (leafM sk 3 0 lf none) := by
  unfold leafM
  rw [calls_bind]
  apply Nat.le_trans _ (Nat.le_add_right _ _)
  change 79 ≤ calls h (leafM.goPairs sk 3 0 lf none (htL 3) (htW 3-1) 0 (9+1) [] [])
  rw [leafM.goPairs,calls_bind,calls_hQuery,calls_bind]
  rw [chainWithSave,calls_bind,chain,calls_pure]
  change 79 ≤ 1 + (79 + 0 + _)
  omega

private theorem tree (h : Hash) (sk : BitVec 128) : ∀ n b,
    79*2^n ≤ calls h (treehashM sk 3 0 none none n b) := by
  intro n
  induction n with
  | zero =>
    intro b
    simp only [treehashM,calls_bind,calls_pure,Nat.add_zero,pow_zero,Nat.mul_one]
    exact leaf _ _ _
  | succ n ih =>
    intro b
    simp only [treehashM,calls_bind,calls_hQuery,calls_pure,Nat.add_zero,pow_succ]
    obtain ⟨l,al,sl⟩ := evalWithAnswerFn h (treehashM sk 3 0 none none n (2*b))
    obtain ⟨r,ar,sr⟩ := evalWithAnswerFn h (treehashM sk 3 0 none none n (2*b+1))
    have hL := ih (2*b)
    have hR := ih (2*b+1)
    omega

theorem keygen (h : Hash) (sk : SecretKey) : 5000 ≤ calls h (WidthProjected.keygen sk) := by
  rw [WidthProjected.keygen,WidthAction.calls_run,keygenIdeal,calls_bind]
  apply Nat.le_trans _ (Nat.le_add_right _ _)
  exact Nat.le_trans (by decide : 5000≤79*2^htHeight 3) (tree _ _ _ _)

theorem sign_pos (h : Hash) (sk : SecretKey) (msg : Message) :
    1 ≤ calls h (WidthPublic.sign (sk,msg)) := by
  rw [WidthPublic.sign,WidthBudget.sign,calls_bind,calls_hQuery]
  omega

theorem sign (h : Hash) (sk : SecretKey) (msg : Message) (raw : Bytes S_BYTES)
    (success : evalWithAnswerFn h (WidthProjected.sign (sk,msg)) = some raw) :
    2500 ≤ calls h (WidthPublic.sign (sk,msg)) := by
  rw [WidthBudget.projected_sign_eq] at success
  simp only [WidthPublic.sign,WidthBudget.sign,calls_bind,calls_hQuery,evalWithAnswerFn_hQuery]
  simp only [WidthBudget.sign,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery] at success
  cases sol : evalWithAnswerFn h (searchLoop _ Codebook.decodeHMsg M_FTS 0) with
  | none => rw [sol] at success; cases success
  | some hit =>
    obtain ⟨c,gd⟩ := hit
    simp only [calls_bind,WidthPublic.signPlan,WidthBudget.rawPlan,WidthAction.calls_run,calls_pure]
    have lower := forest (WidthAction.hash WidthProjected.wots h) (skSeedOf sk) gd
    omega

#print axioms keygen
#print axioms sign_pos
#print axioms sign
end ShrincsGolfCandidate.Bgs4.WidthQueryCredit
