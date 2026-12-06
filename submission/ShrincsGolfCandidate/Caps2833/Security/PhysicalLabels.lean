import ShrincsGolfCandidate.Caps2833.Security.SaltKey
import ShrincsGolfCandidate.Caps2833.Security.LabelHt
import ShrincsGolfCandidate.Caps2833.Signer.ActiveSites
import ShrincsGolfCandidate.Caps2833.Security.SharedReplay
import ShrincsGolfCandidate.Caps2833.Signer.GrindCharge
import ShrincsGolfCandidate.Caps2833.Security.ForestCalls
import ShrincsGolfCandidate.Caps2833.Security.LabelSession
import ShrincsGolfCandidate.Caps2833.Security.GameObserved

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.PacketWords
open ShrincsGolf F5Caps2833.OracleSites F5Caps2833.PublicOracle F5Caps2833.PacketLaw Logical Signer
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

private theorem samePoint (p:Packet) (i:Fin (blocks (shape p))) : pointAt p i=PrivateSites.pointAt p i := by
   rcases p with _|((_|⟨⟩)|(_|⟨⟩)) <;>rfl

theorem used_starts (h:Hash) (sk:SecretKey) (p:Position) :
    Labelled.StartsAgree h sk (labelStart (familyOf (JointCells.raw h sk))) p := by
   intro l lf lfOk c cOk
   apply start_at
   obtain ⟨P,size,slot,addresses⟩:=PrivateSites.grouping p l lf c lfOk cOk
   refine ⟨P,size,slot,?_⟩
   intro k j
   rw [samePoint]
   exact addresses k j

theorem used_guards (h:Hash) (sk:SecretKey) (d:Forest.Decoded) (r:Fin 12) :
    guards (familyOf (JointCells.raw h sk)) d r=Forest.guardTape (m:=Id) h sk d r := by
   apply guard_eq
   intro active g hg j hj
   have b:r.val=5 ∧ g < 8 ∨ r.val=11 ∧ g < 4 := by
      have yes:r.val=5 ∨ r.val=11:=by simpa only [Forest.guarded,decide_eq_true_eq] using active
      rcases yes with h|h <;> simp [h] at hg <;> tauto
   obtain ⟨P,full,addresses⟩:=PrivateSites.guard_grouping d r g b
   have sz:group (shape P)=512:=by rw [full];rfl
   refine ⟨P,sz,by simpa only [sz] using hj,?_⟩
   intro k t
   rw [samePoint]
   exact addresses k t

#print axioms used_starts
#print axioms used_guards
end
end ShrincsGolfCandidate.Caps2833.Security.PacketWords
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.RawCalls
open ShrincsGolf OracleComp OracleSpec F5_2871.SecTransfer Logical Signer
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

theorem layer_calls (h:Hash) (sk:SecretKey) (seeds:StartFn) (p:Position) (l:Fin 4) (child:Dig)
    (same:Labelled.StartsAgree h sk seeds p) :
    Erases h (Labelled.layer seeds p l child) (layerProgram sk p l child) := by
   unfold Labelled.layer layerProgram
   apply Erases.next h (tree_calls h sk seeds (route p) l (treeId p l) _ (same l))
   apply Erases.same

private theorem follow {A B:Type} (h:Hash) {a b:OracleComp HashSpec A} (first:Erases h a b)
    {f g:A→OracleComp HashSpec B} (next:∀v,Erases h (f v) (g v)) : Erases h (a >>= f) (b >>= g) :=
    Erases.next h first (next _)

theorem ht_calls (h:Hash) (sk:SecretKey) (seeds:StartFn) (p:Position) (child:Dig)
    (same:Labelled.StartsAgree h sk seeds p) :
    Erases h (Labelled.ht seeds p child) (htProgram sk p child) := by
   unfold Labelled.ht htProgram
   apply follow h (layer_calls h sk seeds p 0 child same)
   rintro ⟨ra,oa⟩
   try dsimp only
   cases ha:capOpening p 0 0 oa with
   | none=>apply Erases.same
   | some a=>
     apply follow h (layer_calls h sk seeds p 1 ra same)
     rintro ⟨rb,ob⟩
     try dsimp only
     cases hb:capOpening p 1 (coarse p 0 a) ob with
     | none=>apply Erases.same
     | some b=>
       apply follow h (layer_calls h sk seeds p 2 rb same)
       rintro ⟨rc,oc⟩
       try dsimp only
       cases hc:capOpening p 2 (coarse p 0 a+coarse p 1 b) oc with
       | none=>apply Erases.same
       | some c=>
         apply follow h (layer_calls h sk seeds p 3 rc same)
         rintro ⟨rd,od⟩
         try dsimp only
         cases hd:capOpening p 3 (coarse p 0 a+coarse p 1 b+coarse p 2 c) od <;> apply Erases.same

#print axioms ht_calls
end
end ShrincsGolfCandidate.Caps2833.Security.RawCalls
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Labelled
open ShrincsGolf OracleComp OracleSpec Signer Logical F5Caps2833 F5Caps2833.PublicOracle PacketWords
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def publicKey (f:Family) : OracleComp HashSpec PublicKey := do
   let t ← tree (labelStart f) false 3 0 none
   return BitVec.ofNat 128 (project 112 t.root)

def signer (seeds:JointCells.Seeds) (f:Family) (msg:Message) : OracleComp HashSpec (Option (Bytes 2833)) := do
   let some value ← forest (BitVec.ofFin (seeds msg)) (guards f) msg | return none
   let result ← ht (labelStart f) value.decode.position value.claim
   return result.map (fun v=>Wire.encode value.decode.route
      (material value.decode.route value.salt value.openings v))

def realSeeds (h:Hash) (sk:SecretKey) : JointCells.Seeds := fun m=>(h (Forest.seedQuery sk m)).toFin

theorem publicKey_real (h:Hash) (sk:SecretKey) :
   evalWithAnswerFn h (publicKey (familyOf (JointCells.raw h sk)))=keygen h sk := by
   let p:Position:=(0,0)
   have agree:=used_starts h sk p 3
   change ∀lf,lf < leafCount false 3→∀c,c < (params (leafRoute false 3 lf) 3).len→_ at agree
   simp only [publicKey,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
   exact (congrArg (fun t:TreeResult=>BitVec.ofNat 128 (project 112 t.root)) (tree_eq h sk _ false 3 0 none agree)).trans (keygen_eval h sk)

theorem signer_real (h:Hash) (sk:SecretKey) (msg:Message) :
   evalWithAnswerFn h (signer (realSeeds h sk) (familyOf (JointCells.raw h sk)) msg)=Logical.sign h sk msg := by
   simp only [signer,realSeeds,BitVec.ofFin_toFin,evalWithAnswerFn_bind,
       forest_eq h sk _ msg (used_guards h sk),Logical.sign]
   cases out:Forest.sign h sk msg with
   | none=>rfl
   | some value=>
      simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure,
         ht_eq h sk _ value.decode.position value.claim (used_starts h sk value.decode.position)]
      change Option.map _ (htSign h sk value.decode.position value.claim) = (htSign h sk value.decode.position value.claim).bind _
      cases htSign h sk value.decode.position value.claim <;>rfl

#print axioms publicKey_real
#print axioms signer_real
end
end ShrincsGolfCandidate.Caps2833.Security.Labelled
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.RawCalls
open ShrincsGolf OracleComp OracleSpec F5_2871.SecTransfer Logical Signer PacketWords
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

private theorem final_calls {A B:Type} (h:Hash) (a:OracleComp HashSpec A) (f:A→B) :
  calls h (a >>= fun t=>pure (f t))=calls h a := by rw [bind_calls,pure_calls,Nat.add_zero]

theorem key_calls (h:Hash) (sk:SecretKey) :
   calls h (Labelled.publicKey (familyOf (JointCells.raw h sk)))≤calls h (treeProgram sk false 3 0 none) := by
   let f:=familyOf (JointCells.raw h sk)
   let p:Position:=(0,0)
   have agree:=used_starts h sk p 3
   change ∀lf,lf < leafCount false 3→∀c,c < (params (leafRoute false 3 lf) 3).len→_ at agree
   have le: calls h (Labelled.tree (labelStart f) false 3 0 none) ≤ calls h (treeProgram sk false 3 0 none) :=
      (tree_calls h sk _ false 3 0 none agree).cost
   exact (final_calls h (Labelled.tree (labelStart f) false 3 0 none)
     (fun y=>BitVec.ofNat 128 (project 112 y.root))).le.trans le

#print axioms key_calls
end
end ShrincsGolfCandidate.Caps2833.Security.RawCalls
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.LabelSession
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist F5_2871.SecTransfer GameLog
open F5Caps2833.OracleSites F5Caps2833.PublicOracle
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev Verifier := Message→PublicKey→Bytes 2833→OracleComp HashSpec Bool

def staged (v:Verifier) (z:JointCells.Seeds) (f:Family) : LabelSession.Entries :=
 ⟨Labelled.publicKey f,Labelled.signer z f,v⟩

def policy (h:Hash) (v:Verifier) : Bills
 | .keygen,sk=>calls h (Labelled.publicKey (PacketWords.familyOf (JointCells.raw h sk)))
 | .sign,(sk,m)=>calls h (Labelled.signer (Labelled.realSeeds h sk) (PacketWords.familyOf (JointCells.raw h sk)) m)
 | .verify,(m,p,s)=>calls h (v m p s)

theorem real_code (h:Hash) (sk:SecretKey) (v:Verifier) (ext:∀m p s,evalWithAnswerFn h (v m p s)=Logical.verify h p m s) :
 At h sk (policy h v) (staged v (Labelled.realSeeds h sk) (PacketWords.familyOf (JointCells.raw h sk))) :=
  ⟨Labelled.publicKey_real h sk,Labelled.signer_real h sk,ext,rfl,fun _=>rfl,fun _ _ _=>rfl⟩

def response (v:Verifier) (a:Adversary sizes) (z:JointCells.Seeds) (f:Family) :=
  count (game (staged v z f) a) 0

theorem finite_real (D:Finset Query) (inc:∀k x,JointCells.loc k x∈D) (sk:SecretKey) (t:D→Digest)
    (v:Verifier) (a:Adversary sizes) (ext:∀h m p s,evalWithAnswerFn h (v m p s)=Logical.verify h p m s) :
  simulateQ (fixed (PacketHybrid.extend D t))
    (response v a (JointCells.readSeeds D inc (Salt.halves sk) t) (JointCells.readFamily D inc (Salt.halves sk) t)) =
   (specGameWithKey (PacketHybrid.extend D t) (GameLog.entries (PacketHybrid.extend D t) (policy (PacketHybrid.extend D t) v)) a sk).run 0 := by
   let h:=PacketHybrid.extend D t
   have seeds:JointCells.readSeeds D inc (Salt.halves sk) t=Labelled.realSeeds h sk:=
     funext (fun m=>(JointCells.physical_replay D inc sk t m).1)
   have labels:= (JointCells.physical_replay D inc sk t (0:Message)).2
   rw [seeds,labels]
   exact game_eq h sk _ _ (real_code h sk v (ext h)) a 0

#print axioms finite_real
end
end ShrincsGolfCandidate.Caps2833.Security.LabelSession
end
