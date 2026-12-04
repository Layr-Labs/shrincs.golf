import ShrincsGolfCandidate.BigRung.GroupedScanFacts
import ShrincsGolfCandidate.BigRung.Spec.Correct

namespace ShrincsGolfCandidate.BigRung.GroupedSpec
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.BigRung.Spec

abbrev Part := Nat × List (BitVec 129) × List (BitVec 128)

theorem layerRoot_honest (H : Hash) (L : LayerP) (sk : SecretKey) (i q : Nat) (x : List Nat)
    (valid : DigitsOk L x) :
    let tree := eval H (otsTree L sk i (q/2^L.h) (q%2^L.h) (some x))
    eval H (layerRoot L i q x tree.2) = tree.1 := by
  simp only [layerRoot,eval_bind,eval_mapM,eval_ask]
  exact layer_verify H L sk i q x valid

/-- Success of the signing traversal implies that the grouped verifier reconstructs
its actual sequence of counters. This holds for every initial message and fixed oracle. -/
theorem layers_replay (H : Hash) (sk : SecretKey) (idx : Nat) :
    ∀ (n i : Nat) (msg : BitVec 128) (ls : List Part), i+n≤frozen.d →
    eval H (layersSign frozen sk idx i msg n)=some ls →
    ∀ p : SigParts, (∀ k<n, base (p.ctrs.getD (i+k) 0)=base (ls.getD k default).1 ∧
      p.lparts.getD (i+k) ([],[])=(ls.getD k default).2) →
    ∃ top, eval H (scanLayers idx p i msg n) = some (ls.map Prod.fst,top) := by
  intro n
  induction n with
  | zero =>
    intro i msg ls _ signed p _
    change some [] = some ls at signed
    cases signed
    exact ⟨msg,rfl⟩
  | succ n ih =>
    intro i msg ls hi signed p parts
    let L := frozen.layer i
    let q := idx/2^frozen.off i
    cases sr : eval H (search (layerInput i q msg) (decodeDigits L) 0 (2^L.ctrBits)) with
    | none =>
      dsimp only [q,L] at sr
      simp only [layersSign,eval_bind,sr,eval_pure] at signed
      contradiction
    | some pair =>
      obtain ⟨c,x⟩ := pair
      have yes := (hit H _ _ (fun _ => rfl) sr).2.2.1
      have hx := frozen_digitsOk i _ x (by omega) yes
      let tr := eval H (otsTree L sk i (q/2^L.h) (q%2^L.h) (some x))
      cases remain : eval H (layersSign frozen sk idx (i+1) tr.1 n) with
      | none =>
        dsimp only [q,L] at sr
        dsimp only [tr,q,L] at remain
        simp only [layersSign,eval_bind,sr,remain,eval_pure] at signed
        contradiction
      | some tail =>
        have found : (c,tr.2.1,tr.2.2)::tail=ls := by
          dsimp only [q,L] at sr
          dsimp only [tr,q,L] at remain
          simpa only [layersSign,eval_bind,sr,remain,eval_pure,Option.some.injEq] using signed
        subst ls
        have hp := parts 0 (by omega)
        simp only [Nat.add_zero,List.getD_cons_zero] at hp
        obtain ⟨top,rest⟩ := ih (i+1) tr.1 tail (by omega) remain p (fun k hk => by
          simpa only [List.getD_cons_succ,show i+(k+1)=i+1+k by omega] using parts (k+1) (by omega))
        have matched := hit_group H _ _ (fun _ => rfl) sr
        have step := layerRoot_honest H L sk i q x hx
        refine ⟨top,?_⟩
        simp only [scanLayers,eval_bind,hp.1]
        dsimp only [L,q] at matched
        rw [matched]
        simp only [eval_bind,hp.2]
        rw [step,rest]
        rfl

/-- Recalculate the few-time root from the actual forest opening at any accepted digest. -/
theorem forestRoot_honest (H : Hash) (sk : SecretKey) (d : BitVec 256) (f : Gen.DigestFields)
    (hf : frozen.parseDigest d=some f) (p : SigParts)
    (parts : p.fparts=(eval H (forest frozen sk f.idx f.cs (some (f.ranks.map frozen.unrankCodeword)))).2) :
    eval H (forestRoot f p) = (eval H (forest frozen sk f.idx f.cs (some (f.ranks.map frozen.unrankCodeword)))).1 := by
  obtain ⟨-,_,rlen,hcs⟩ := parseDigest_facts frozen d f hf
  have same (t : Nat) (ht : t<frozen.kt) :
      (f.ranks.map frozen.unrankCodeword).getD t [] = frozen.unrankCodeword (f.ranks.getD t 0) := by
    rw [← rlen] at ht
    simp [List.getD_eq_getElem?_getD,ht]
  have valid (t : Nat) : WordOk frozen.child ((f.ranks.map frozen.unrankCodeword).getD t []) := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_map]
    cases f.ranks[t]? with
    | none => exact wordOk_nil _
    | some v => exact unrankCodeword_ok _ _
  have len (t : Nat) (ht : t<frozen.kt) : ((f.ranks.map frozen.unrankCodeword).getD t []).length=frozen.child.k := by
    rw [same t ht,unrankCodeword_length]
  let fs := (eval H (forest frozen sk f.idx f.cs (some (f.ranks.map frozen.unrankCodeword)))).2
  have roots : ((List.range frozen.kt).map fun t =>
      eval H (verifyTree frozen f.idx t (f.cs.getD t 0) (frozen.unrankCodeword (f.ranks.getD t 0))
        (fs.getD t ([],[])))) =
      (List.range frozen.kt).map fun t => eval H (verifyTree frozen f.idx t (f.cs.getD t 0)
        ((f.ranks.map frozen.unrankCodeword).getD t []) (fs.getD t ([],[]))) := by
    apply List.map_congr_left
    intro t ht
    rw [same t (List.mem_range.mp ht)]
  simp only [forestRoot,eval_bind,eval_mapM,eval_ask,eval_pure,parts]
  exact (congrArg (fun rs => T128 (H (rootsQuery (wordAF 12 0 0 f.idx) rs))) roots).trans
    (forest_correct H frozen sk f.idx f.cs (f.ranks.map frozen.unrankCodeword) hcs len valid)

end ShrincsGolfCandidate.BigRung.GroupedSpec
