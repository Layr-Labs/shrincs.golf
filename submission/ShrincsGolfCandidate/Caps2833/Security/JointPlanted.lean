import ShrincsGolfCandidate.Caps2833.Security.PlantedAverage
import ShrincsGolfCandidate.Caps2833.Security.SaltCache
import ShrincsGolfCandidate.Caps2833.Security.ForestCalls

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.LabelSession
open ShrincsGolf OracleComp F5_2871.SecPlanting F5_2871.SecTransfer
open F5Caps2833.OracleSites F5Caps2833.PublicOracle PacketHybrid JointCells CoinFamily PublicPlant PacketWords
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

local instance vertex_finite : Finite Vertex:= by
  change Finite (SeedCoord⊕PublicPlant.Address)
  infer_instance
local instance table_type : Fintype (Blind.Table Vertex):=Fintype.ofFinite _
local instance fn_family : Fintype (SeedCoord→Fin Logical.ChainSize):=Fintype.ofFinite _
local instance addr_fam : Fintype (PublicPlant.Address→Fin Logical.ChainSize):=Fintype.ofFinite _
local instance coord_words : Fintype (Words SeedCoord):=Fintype.ofFinite _

private theorem same_mean {X:Type} {i j:Fintype X} {f k:X→ℚ} (e:∀x,f x=k x) : @mean X i f=@mean X j k := by
  cases Subsingleton.elim i j
  exact congrArg mean (funext e)

attribute [local irreducible] mean charged evalWithAnswerFn circuit F5_2871.SecTransfer.extend Circuit.overlay

/-- The measured physical return, the secret-key query invoice and every public
hash share one raw table.  In this representation all hidden seed and public
site labels are produced from a single independent joint table. -/
theorem joint_score {A:Type} (E:Finset Query) (F:Family→Generator) (p:Prepared A) (success:A→Bool) :
  ideal E p success = mean (fun z:Seeds=>mean (fun t:Blind.Table Vertex=>mean (fun base:Words E=>
    let l:=familyAt t
    let h:=painted E (labelStart l) (F l) (publicAt t) base
    indicator (success (evalWithAnswerFn h (p (z,l))))+charged h (p (z,l))))) := by
  let C:=fun (_:Seeds) (l:Family)=>circuit E (labelStart l) (F l)
  rw [ideal_planted E C p success]
  apply congrArg mean;funext z
  let score (l:Family) (g:Words PublicPlant.Address):=mean (fun base:Words E=>
    let h:=painted E (labelStart l) (F l) g base
    indicator (success (evalWithAnswerFn h (p (z,l))))+charged h (p (z,l)))
  calc
   _ = mean (fun l:Family=>mean (score l)) := by
     apply same_mean;intro l;apply same_mean;intro g
     apply same_mean;intro base;rfl
   _ = mean (fun t:Blind.Table Vertex=>score (familyAt t) (publicAt t)) := (table_average score).symm
   _ = _ := by apply same_mean;intro t;apply same_mean;intro base;rfl

#print axioms joint_score
end
end ShrincsGolfCandidate.Caps2833.Security.LabelSession
