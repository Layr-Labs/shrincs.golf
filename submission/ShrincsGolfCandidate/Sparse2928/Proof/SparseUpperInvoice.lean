import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperGates

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleSpec V3.Requests V3.SparseBlindGame
open _root_.Sparse2928.Digits
open scoped ENNReal
set_option maxHeartbeats 800000

def Gate.admissible : Gate → Prop
  | .step l _ i j k _ => i.val<2^htH l ∧ j.val<htL l ∧ k.val<htW l-1
  | .leaf l _ i _ => i.val<2^htH l
  | .branch l _ p h _ _ _ => p.val<2^(htH l-(h.val+1))

noncomputable def registered (q : Query) : Option (Frame Site) := by
  classical
  exact if hit : ∃ g : Gate, g.query=q ∧ g.admissible then some hit.choose.frame else none

theorem registered_gate (g : Gate) (ok : g.admissible) : registered g.query=some g.frame := by
  classical
  have e : ∃ f : Gate,f.query=g.query ∧ f.admissible:=⟨g,rfl,ok⟩
  simp only [registered,dif_pos e]
  exact congrArg (fun k : Gate=>some k.frame) (query_injective e.choose_spec.1)

theorem registered_spec (q : Query) (f : Frame Site) (found : registered q=some f) :
    ∃ g : Gate, g.query=q ∧ g.admissible ∧ g.frame=f := by
  classical
  unfold registered at found
  split at found
  · rename_i e
    exact ⟨e.choose,e.choose_spec.1,e.choose_spec.2,Option.some.inj found⟩
  · cases found

theorem legacy_tag (q : Query) : tagOf q=(extractHeader q).tag%4 := by
  simp only [tagOf,extractHeader,parseHeader,BitVec.extractLsb'_toNat,Nat.shiftRight_zero]
  omega

theorem Gate.tag_zero (g : Gate) : tagOf g.query=0 := by
  rw [legacy_tag]
  cases g with
  | step l t i j k x =>
    have tag:=fields_step 0 l i j k t x (by decide) (by omega) i.isLt j.isLt k.isLt
    exact congrArg (fun f : Fields =>f.tag%4) tag
  | leaf l t i x =>
    exact congrArg (fun f : Fields =>f.tag%4) (fields_leaf l i t x (by omega) i.isLt)
  | branch l t p h _ a b =>
    exact congrArg (fun f : Fields=>f.tag%4) (fields_pair 2 l p h t (Frames.asWide a) (Frames.asWide b)
      (by decide) (by omega) (by omega) h.isLt)

theorem public_request_risk (g : V3.BlindCore.Table Site) (hi : HighTable Site)
    (q : Query) (s : State Site) (history : List Issued) (sync : Synchronized s.seen history)
    (out : (BitVec 256 × State Site) × Nat)
    (run : out ∈ support (V3.BlindCore.billed g (request registered hi q s))) :
    V3.BlindCore.invoice out ≤ if tagOf q=0 then V3.BlindCore.risk + V3.BlindCore.unitRisk else 0 := by
  apply request_risk registered g hi q s out _ _ run
  · intro ok
    obtain ⟨f,hf⟩:=Option.isSome_iff_exists.mp ok
    obtain ⟨gate,rfl,ok,eq⟩:=registered_spec q f hf
    exact gate.tag_zero
  · intro f hf
    obtain ⟨gate,rfl,ok,rfl⟩:=registered_spec q f hf
    exact gate.ready sync

theorem known_start (history : List Issued) (l : Fin 4) (t : Word) (i : Fin 4096)
    (j : Fin 32) (k : Fin 128) :
    Visible history (chainAt l t i j k) ↔ ChainVisible history l t i j k := by
  by_cases e:k=0
  · subst k;simp [chainAt,Visible]
  · have pos:k.val≠0 := fun a=>e (Fin.ext a)
    simp only [chainAt,if_neg e,Visible]
    rw [show k.val-1+1=k.val by omega]

theorem Gate.closed (history : List Issued) (g : Gate) (ok : g.admissible)
    (inputs : ∀ p∈g.frame.inputs,Visible history p.1) : Visible history g.frame.site := by
  cases g with
  | step l t i j k x =>
    have start := (known_start history l t i j k).mp (inputs _ (List.mem_cons_self ..))
    exact chain_monotone history l t i j k ok.2.2 start
  | leaf l t i tips =>
    let j : Fin (htL l):=⟨0,by have:=(range_width l).2.2.1;omega⟩
    have start := inputs (endpointPairs l t i tips j) (List.mem_ofFn.mpr ⟨j,rfl⟩)
    exact leaf_closed history l t i ((end_seen history l t i j).mp start)
  | branch l t p h below a b =>
    have left := inputs _ (List.mem_cons_self ..)
    exact parent_closed history l t h p below ((merkle_visible history l t (leftIx p) h).mp left)

theorem request_within_closure (hi : HighTable Site) (q : Query) (s : State Site)
    (history : List Issued) (old : Within (Visible history) s)
    (out : BitVec 256 × State Site) (run : out∈support (request registered hi q s)) :
    Within (Visible history) out.2 := by
  apply request_within registered hi q s (Visible history) old _ out run
  intro f hf
  obtain ⟨gate,rfl,ok,rfl⟩:=registered_spec q f hf
  exact gate.closed history ok

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.public_request_risk
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.request_within_closure
