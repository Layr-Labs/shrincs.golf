import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperRegister
import ShrincsGolfCandidate.V3.SecCodec

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SecCodec V3.SparseBlindGame
open _root_.Sparse2928.Digits
set_option maxHeartbeats 850000
set_option maxRecDepth 9000

theorem flatten_encode (x : Node129) : PublicVerify.flatten x=encodeNode129 x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [PublicVerify.flatten,encodeNode129,encodeNode,V3.Spec.packNode16,node129To128,BitVec.getLsbD_append]
  split_ifs <;> first | rfl | omega

theorem full_matched (x : Node129) (v : BitVec 129) (m : (fullLabel x).Matches v) :
    x=decodeNode129 v := by
  change v=PublicVerify.flatten x at m
  rw [m,flatten_encode,decodeNode129_encodeNode129]

theorem narrow_matched (x : Node) (v : BitVec 129) (m : (siblingLabel (Frames.asWide x)).Matches v) :
    x=decodeNode (v.extractLsb' 0 128) := by
  change v.extractLsb' 0 128=V3.Spec.packNode16 x at m
  rw [m]
  exact (V3.Spec.unpackNode16_packNode16 x).symm

def Gate.plant (g : V3.BlindCore.Table Site) : Gate → Gate
  | .step l t i j k _ => .step l t i j k (decodeNode129 (g (chainAt l t i j k)))
  | .leaf l t i _ => .leaf l t i (fun j=>decodeNode129 (g (endSite l t i j)))
  | .branch l t p h valid _ _ => .branch l t p h valid
      (decodeNode ((g (merkleAt l t (leftIx p) h)).extractLsb' 0 128))
      (decodeNode ((g (merkleAt l t (rightIx p) h)).extractLsb' 0 128))

/-- All proposed preimages of an upper site use the same query once its
    planted input labels match. Leaf tips retain their 129th bits. -/
theorem Gate.eq_plant (g : V3.BlindCore.Table Site) (a : Gate) (m : a.frame.Matches g) :
    a=a.plant g := by
  cases a with
  | step l t i j k x =>
    exact congrArg (Gate.step l t i j k) (full_matched x _ (m _ (List.mem_cons_self ..)))
  | leaf l t i xs =>
    apply congrArg (Gate.leaf l t i)
    funext j
    exact full_matched _ _ (m (endpointPairs l t i xs j) (List.mem_ofFn.mpr ⟨j,rfl⟩))
  | branch l t p h valid a b =>
    have left:=narrow_matched a _ (m _ (List.mem_cons_self ..))
    have right:=narrow_matched b _ (m _ (List.mem_cons_of_mem _ (List.mem_singleton_self ..)))
    exact congrArg₂ (Gate.branch l t p h valid) left right

def registeredQuery (g : V3.BlindCore.Table Site) : Site → Option Query
  | .seed .. => none
  | .link l t i j k => some (Frames.stepRequest 0 l i j k t (decodeNode129 (g (chainAt l t i j k))))
  | .leaf l t i => some (Frames.leafRequest l i t (fun j=>decodeNode129 (g (endSite l t i j))))
  | .branch l t i h => if usable : i.val<2048 then
      let p : Fin 2048:=⟨i.val,usable⟩
      some (Frames.pairRequest 2 l p h t
        (Frames.asWide (decodeNode ((g (merkleAt l t (leftIx p) h)).extractLsb' 0 128)))
        (Frames.asWide (decodeNode ((g (merkleAt l t (rightIx p) h)).extractLsb' 0 128))))
    else none

theorem Gate.planted_query (g : V3.BlindCore.Table Site) (a : Gate) :
    registeredQuery g a.frame.site=some (a.plant g).query := by
  cases a with
  | step | leaf => rfl
  | branch l t p h valid a b =>
    change (if usable : p.val<2048 then _ else _)=_
    rw [dif_pos p.isLt]
    rfl

theorem canonical_input {g : V3.BlindCore.Table Site} {q : Query} {f : Frame Site}
    (frame : registered q=some f) (m : f.Matches g) : registeredQuery g f.site=some q := by
  obtain ⟨a,rfl,_,rfl⟩:=registered_spec q f frame
  exact a.planted_query g |>.trans (congrArg (fun b : Gate=>some b.query) (a.eq_plant g m).symm)

/-- An actual registered request that hits its planted output on a clear run is
    the unique canonical public query and knew each of its inputs beforehand. -/
theorem registered_no_collision (g : V3.BlindCore.Table Site) (hi : HighTable Site) (residual : Hash)
    (a : Gate) (admissible : a.admissible) (s : State Site) (bad : Bool)
    (valid : Coherent registered g residual s)
    (out : (BitVec 256 × State Site) × (V3.BlindCore.Record Site × Bool))
    (step : out∈support ((simulateQ (V3.BlindCore.fixedMonitor g residual)
      (request registered hi a.query s)).run (s.seen,bad))) (clear : out.2.2=false)
    (hit : OutputHit g a.query a.frame.site (reference registered g hi residual a.query)) :
    registeredQuery g a.frame.site=some a.query ∧ ∀ p∈a.frame.inputs,V3.SparseBlindGame.Visible s.seen p := by
  have e:=request_no_collision registered g hi residual a.query (a.plant g).query s bad valid a.frame
    (registered_gate a admissible) (fun m=>congrArg Gate.query (a.eq_plant g m)) out step clear hit
  exact ⟨(a.planted_query g).trans (congrArg some e.1.symm),e.2⟩

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.registered_no_collision
