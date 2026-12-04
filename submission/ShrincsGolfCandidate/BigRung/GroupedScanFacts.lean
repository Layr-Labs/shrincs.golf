import ShrincsGolfCandidate.BigRung.GroupedScan
import ShrincsGolfCandidate.BigRung.Spec.Searches

namespace ShrincsGolfCandidate.BigRung.GroupedSpec
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.BigRung.Spec

variable {α : Type}

theorem hit (hash : Hash) (inp : Nat → Query) (acc : BitVec 256 → Option α)
    (one : ∀ c, (inp c).blocks=1) {start fuel c : Nat} {x : α}
    (win : eval hash (search inp acc start fuel)=some (c,x)) :
    start ≤ c ∧ c < start+fuel ∧ acc (hash (inp c))=some x ∧
    ∀ j, start ≤ j → j<c → acc (hash (inp j))=none := by
  rcases search_cases hash inp acc one fuel start with
    ⟨no,-,-⟩ | ⟨k,hk,w,found,accept,-,prior⟩
  · rw [no] at win; contradiction
  · rw [found] at win; cases win
    refine ⟨by omega,by omega,accept,?_⟩
    intro j hj hjk
    have eq : start+(j-start)=j := by omega
    exact (congrArg (fun u => acc (hash (inp u))) eq).symm.trans (prior (j-start) (by omega))

theorem first (hash : Hash) (inp : Nat → Query) (acc : BitVec 256 → Option α)
    (one : ∀ c, (inp c).blocks=1) {start fuel c : Nat} {x : α}
    (lo : start≤c) (hi : c<start+fuel) (accept : acc (hash (inp c))=some x)
    (prior : ∀ j, start≤j → j<c → acc (hash (inp j))=none) :
    eval hash (search inp acc start fuel)=some (c,x) := by
  rcases search_cases hash inp acc one fuel start with
    ⟨no,-,all⟩ | ⟨k,hk,w,found,yes,-,before⟩
  · have bad := all (c-start) (by omega); rw [Nat.add_sub_of_le lo,accept] at bad; contradiction
  · have eq : start+k=c := by
      rcases lt_trichotomy (start+k) c with h|h|h
      · have bad := prior (start+k) (by omega) h; rw [yes] at bad; contradiction
      · exact h
      · have bad := before (c-start) (by omega); rw [Nat.add_sub_of_le lo,accept] at bad; contradiction
    rw [eq] at found yes
    rw [accept] at yes
    exact found.trans (congrArg (fun y => some (c,y)) (Option.some.inj yes).symm)

theorem hit_group (hash : Hash) (inp : Nat → Query) (acc : BitVec 256 → Option α)
    (one : ∀ c, (inp c).blocks=1) {cut c : Nat} {x : α}
    (found : eval hash (search inp acc 0 cut)=some (c,x)) :
    eval hash (search inp acc (base c) 106)=some (c,x) := by
  obtain ⟨-, -, yes, prior⟩ := hit hash inp acc one found
  apply first hash inp acc one (by unfold base; omega) (by unfold base; omega) yes
  exact fun j _ h => prior j (by omega) h

theorem blocks_search106 (hash : Hash) (inp : Nat → Query) (acc : BitVec 256 → Option α)
    (one : ∀ c, (inp c).blocks=1) (start : Nat) :
    blocks hash (search inp acc start 106) ≤ 106 := by
  rcases search_cases hash inp acc one 106 start with ⟨-,cost,-⟩ | ⟨k,hk,x,-,-,cost,-⟩ <;> omega

/-- Evaluate the old one-time path using the digit vector selected by its exact counter. -/
theorem old_layer_step (hash : Hash) (idx : Nat) (p : SigParts) (i fuel : Nat) (msg : BitVec 128)
    (x : List Nat)
    (yes : decodeDigits (frozen.layer i) (hash (layerInput i (idx/2^frozen.off i) msg (p.ctrs.getD i 0))) = some x) :
    eval hash (verifyLayers frozen idx p i msg (fuel+1)) =
    eval hash (verifyLayers frozen idx p (i+1)
      (eval hash (layerRoot (frozen.layer i) i (idx/2^frozen.off i) x (p.lparts.getD i ([],[])))) fuel) := by
  simp only [verifyLayers,eval_bind,eval_ask,yes,layerRoot]

theorem layers_sound (hash : Hash) (idx : Nat) (p : SigParts) :
    ∀ (n i : Nat) (m : BitVec 128) (cs : List Nat) (top : BitVec 128),
    eval hash (scanLayers idx p i m n)=some (cs,top) →
    cs.length=n ∧
    (∀ k<n, base (p.ctrs.getD (i+k) 0) ≤ cs.getD k 0 ∧ cs.getD k 0 < base (p.ctrs.getD (i+k) 0)+106) ∧
    ∀ p' : SigParts, p'.lparts=p.lparts →
      (∀ k<n, p'.ctrs.getD (i+k) 0=cs.getD k 0) →
      eval hash (verifyLayers frozen idx p' i m n)=some top := by
  intro n
  induction n with
  | zero =>
    intro i m cs top h
    change some ([],m)=some (cs,top) at h
    cases h
    exact ⟨rfl,fun k hk => False.elim ((Nat.not_lt_zero _) hk),fun _ _ _ => rfl⟩
  | succ n ih =>
    intro i m cs top h
    let L := frozen.layer i
    let q := idx/2^frozen.off i
    cases sr : eval hash (search (layerInput i q m) (decodeDigits L) (base (p.ctrs.getD i 0)) 106) with
    | none => dsimp only [L,q] at sr; simp only [scanLayers,eval_bind,sr,eval_pure] at h; contradiction
    | some a =>
      obtain ⟨c,x⟩ := a
      dsimp only [L,q] at sr
      obtain ⟨lo,hi,yes,-⟩ := hit hash _ _ (fun _ => rfl) sr
      let current := eval hash (layerRoot L i q x (p.lparts.getD i ([],[])))
      cases rest : eval hash (scanLayers idx p (i+1) current n) with
      | none => dsimp only [current,L,q] at rest; simp only [scanLayers,eval_bind,sr,rest,eval_pure] at h; contradiction
      | some result =>
        obtain ⟨tail,last⟩ := result
        dsimp only [current,L,q] at rest
        simp only [scanLayers,eval_bind,sr,rest,eval_pure,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨length,bounds,valid⟩ := ih _ _ _ _ rest
        refine ⟨by simp [length],?_,?_⟩
        · intro k hk; cases k with
          | zero => simpa using And.intro lo hi
          | succ k => simpa only [List.getD_cons_succ,show i+(k+1)=i+1+k by omega] using bounds k (by omega)
        · intro p' same ctrs
          have hc := ctrs 0 (by omega)
          simp only [Nat.add_zero,List.getD_cons_zero] at hc
          rw [old_layer_step hash idx p' i n m x (by rw [hc]; exact yes),same]
          apply valid p' same
          intro k hk
          have hc' := ctrs (k+1) (by omega)
          simpa only [List.getD_cons_succ,show i+(k+1)=i+1+k by omega] using hc'

end ShrincsGolfCandidate.BigRung.GroupedSpec
