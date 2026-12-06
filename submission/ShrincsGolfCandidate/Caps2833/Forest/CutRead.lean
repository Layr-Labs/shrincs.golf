import ShrincsGolfCandidate.Caps2833.Forest.PublicCutSeed
import ShrincsGolfCandidate.Caps2833.Forest.VerifyABI

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.ChainDisclosure
open ShrincsGolf Forest OracleComp OracleSpec F5Caps2833 F5Caps2833.Address F5Caps2833.Occupancy Disclosure ForestReceipt PublicPlant.ForestRecipe
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
noncomputable section

theorem row_reads_cut (h:Hash) (d:Decoded) (raw:BitVec 256) (hit:decode raw=some d)
    (r:Fin 12) (c:Fin 5) (live:active r c) (op:Nat→Nat) (v:Nat) :
    ∃q∈log h (rowM ask d op v r),Receives d r c op q :=by
  by_cases tail:c.val=depth r
  · have guard:guarded r=true:=by
      have cert:∀(i:Fin 12)(j:Fin 5),active i j→j.val=depth i→guarded i=true:=by unfold active;decide +kernel
      exact cert r c live tail
    exact guard_used h d r c tail guard raw hit op v
  · have mid:c.val<depth r:=by
      have cert:∀(i:Fin 12)(j:Fin 5),active i j→j.val≠depth i→j.val<depth i:=by unfold active;decide +kernel
      exact cert r c live tail
    rw [row_parts,log_bind,log_bind]
    let n:=rowDepth r-(c.val+1)
    have nc:c.val<rowDepth r:=mid
    have mem:n∈List.range (rowDepth r):=List.mem_range.mpr (by dsimp[n];omega)
    obtain ⟨parent,subset⟩:=log_fold h (levelOp d r op) _ _ n mem
    obtain ⟨q,read,matched⟩:=sibling_used h d r c mid raw hit op parent
    exact ⟨q,List.mem_append_right _ (List.mem_append_right _ (subset q read)),matched⟩

theorem reads_cut (h:Hash) (d:Decoded) (raw:BitVec 256) (hit:decode raw=some d)
    (r:Fin 12) (c:Fin 5) (live:active r c) (op:Fin (52+d.route.toNat)→Nat) :
    ∃q∈log h (verifyM d op),Receives d r c (openAt op) q :=by
  unfold verifyM verifyWith
  rw [log_bind]
  have mem:r∈(List.finRange 12).reverse:=by simp
  obtain ⟨v,part⟩:=log_fold h (rowM ask d (openAt op)) _ 0 r mem
  obtain ⟨q,where',sat⟩:=row_reads_cut h d raw hit r c live (openAt op) v
  exact ⟨q,List.mem_append_left _ (part q where'),sat⟩

theorem verifier_reads_cut (h:Hash) (msg:Message) (bytes:Wire.Raw)
    (d:Decoded) (hit:decode (h (hmsgQuery (Wire.readSalt (Wire.readPlane bytes)) msg))=some d)
    (m:Wire.Material) (decoded:Wire.decode d.route bytes=some m) (r:Fin 12) (c:Fin 5) (live:active r c) :
    ∃q∈log h (verifyForestM bytes msg),Receives d r c (openAt (Logical.forestNodes d.route m)) q :=by
  obtain ⟨q,place,sat⟩:=reads_cut h d _ hit r c live (Logical.forestNodes d.route m)
  refine ⟨q,?_,sat⟩
  unfold verifyForestM
  rw [log_bind]
  apply List.mem_append_right
  have ans:evalWithAnswerFn h (HashSpec.query (hmsgQuery (Wire.readSalt (Wire.readPlane bytes)) msg))=
      h (hmsgQuery (Wire.readSalt (Wire.readPlane bytes)) msg):=rfl
  simp only [ans,hit,decoded,log_bind]
  exact List.mem_append_left _ place
#print axioms verifier_reads_cut
end
end ShrincsGolfCandidate.Caps2833.Security.ChainDisclosure
