import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperWordBound
import ShrincsGolfCandidate.V3.SecFinalTransfer

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3.Requests V3.SparseBlindGame
open _root_.Sparse2928.Digits
set_option maxHeartbeats 800000
set_option maxRecDepth 8100

def inputRank : Site → Nat
  | .seed .. => 0
  | .link _ _ _ _ k => k.val+1
  | .leaf .. => 130
  | .branch _ _ _ h => 131+h.val

theorem chain_rank (l : Fin 4) (t : Word) (i : Fin 4096) (j : Fin 32) (k : Fin 128) :
    inputRank (chainAt l t i j k)=k.val := by
  by_cases e:k=0
  · subst k;simp [chainAt,inputRank]
  · simp only [chainAt,if_neg e,inputRank]
    have pos:k.val≠0:=fun a=>e (Fin.ext a);omega

theorem node_rank (l : Fin 4) (t : Word) (i : Fin 4096) (lev : Fin 32) :
    inputRank (merkleAt l t i lev)=130+lev.val := by
  by_cases e:lev=0
  · subst lev;simp [merkleAt,inputRank]
  · simp only [merkleAt,if_neg e,inputRank]
    have pos:lev.val≠0:=fun a=>e (Fin.ext a);omega

theorem Gate.ranked (a : Gate) (p) (m:p∈a.frame.inputs) : inputRank p.1 < inputRank a.frame.site := by
  cases a with
  | step l t i j k x =>
    change p∈[_] at m;simp only [List.mem_singleton] at m
    subst p;change inputRank (chainAt _ _ _ _ _)<k.val+1;rw [chain_rank];omega
  | leaf l t i x =>
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp m
    change htW l-2+1<130
    have:=(stepBound l).1;omega
  | branch l t p h range a b =>
    change _∈[_,_] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with he|he <;> subst_vars <;> change inputRank (merkleAt _ _ _ _)<131+h.val <;> rw [node_rank] <;> omega

inductive PlantRow where
  | seed (l : Fin 4) (t : Word) (i : Fin 4096) (j : Fin 32)
  | gate (a : Gate)

def PlantRow.query (key : Node) : PlantRow → Query
  | .seed l t i j => Frames.seedRequest key 0 l i j t
  | .gate a => a.query
def PlantRow.frame : PlantRow → Frame Site
  | .seed l t i j => ⟨.seed l t i j,[]⟩
  | .gate a => a.frame
def PlantRow.admissible : PlantRow → Prop
  | .seed l _ i j => i.val<2^htH l ∧ j.val<htL l
  | .gate a => a.admissible

theorem PlantRow.output (key : Node) (r : PlantRow) : decodeSite (r.query key)=some r.frame.site := by
  cases r with
  | seed l t i j=>exact seed_site key l t i j
  | gate a=>exact a.output

def allCanonical (g : V3.BlindCore.Table Site) (key : Node) : Site → Option Query
  | .seed l t i j => some (Frames.seedRequest key 0 l i j t)
  | s=>registeredQuery g s

theorem PlantRow.canonical (g : V3.BlindCore.Table Site) (key : Node) (r : PlantRow)
    (m : r.frame.Matches g) : allCanonical g key r.frame.site=some (r.query key) := by
  cases r with
  | seed=>rfl
  | gate a=>
    have known:= (a.planted_query g).trans (congrArg (fun b : Gate=>some b.query) (a.eq_plant g m).symm)
    cases a <;> exact known

theorem PlantRow.ranked (r : PlantRow) (p) (m:p∈r.frame.inputs) : inputRank p.1 < inputRank r.frame.site := by
  cases r with
  | seed=>cases m
  | gate a=>exact a.ranked p m

noncomputable def choosePlant (key : Node) (q : Query) : Option PlantRow := by
  classical
  exact if yes : ∃ a : PlantRow,a.query key=q ∧ a.admissible then some yes.choose else none

def legacy (f : Frame Site) : V3.SecBlindGame.Frame Site:=⟨f.site,f.inputs⟩
noncomputable def plantDecode (key : Node) (q : Query) : Option (V3.SecBlindGame.Frame Site) :=
  (choosePlant key q).map fun r=>legacy r.frame

theorem plant_spec (key : Node) (q : Query) (f : V3.SecBlindGame.Frame Site) (hf : plantDecode key q=some f) :
    ∃ r : PlantRow, r.query key=q ∧ r.admissible ∧ legacy r.frame=f := by
  obtain ⟨r,chosen,exactFrame⟩:=Option.map_eq_some_iff.mp hf
  unfold choosePlant at chosen
  split at chosen
  next hit=>
    obtain rfl:=Option.some.inj chosen
    exact ⟨_,hit.choose_spec.1,hit.choose_spec.2,exactFrame⟩
  next=>cases chosen

def lowTable (w : V3.SecPlanting.Words Site) : V3.BlindCore.Table Site:=fun s=>(w s).extractLsb' 0 129

theorem plant_law (key : Node) (E : Finset Query) :
    V3.SecFinalTransfer.DecoderLaw E (plantDecode key) inputRank lowTable := by
  constructor
  · intro g g' q f hf agree
    obtain ⟨r,_,_,rfl⟩:=plant_spec key q f hf
    have labels (p) (m:p∈r.frame.inputs) : lowTable g p.1=lowTable g' p.1 :=
      congrArg (fun w : BitVec 256=>w.extractLsb' 0 129) (agree _ (r.ranked p m))
    constructor
    · intro good p m;exact labels p m ▸ good p m
    · intro good p m;exact (labels p m).symm ▸ good p m
  · intro g q q' f f' hf hf' hs m m'
    obtain ⟨r,er,_,rfl⟩:=plant_spec key q f hf
    obtain ⟨r',er',_,rfl⟩:=plant_spec key q' f' hf'
    have eq : r.frame.site=r'.frame.site:=hs
    have left:=r.canonical (lowTable g) key m
    have right:=r'.canonical (lowTable g) key m'
    rw [eq] at left
    exact Subtype.ext (er.symm.trans ((Option.some.inj (left.symm.trans right)).trans er'))

noncomputable def plantCircuit (key : Node) (E : Finset Query) : V3.SecPlanting.Circuit Site E :=
  V3.SecFinalTransfer.circuitOfDecoder E (plantDecode key) inputRank lowTable (plant_law key E)

theorem plant_law_uniform (key : Node) (E : Finset Query) {α : Type}
    (observe : V3.SecPlanting.Words E→ProbComp α) :
    𝒮[(($ᵗ V3.SecPlanting.Words E) >>= observe)]=
    𝒮[(($ᵗ (V3.SecPlanting.Words Site × V3.SecPlanting.Words E)) >>= fun w=>
      observe ((plantCircuit key E).overlay w.1 w.2))] := (plantCircuit key E).overlay_bind observe

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.plant_law_uniform
