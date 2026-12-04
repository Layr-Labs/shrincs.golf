import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerRank
import ShrincsGolfCandidate.V3.SecFinalTransfer
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3.Requests V3.SparseBlindGame
set_option maxHeartbeats 850000
set_option maxRecDepth 8500

inductive PlantRow where
  | seed (s : Rounds) (addr : Word) (i : Fin 16)
  | gate (g : Physical)

def PlantRow.query (key : Node) : PlantRow→Query
  | .seed s t i => Frames.seedRequest key 1 s i 0 t
  | .gate a=>a.query

def PlantRow.frame : PlantRow→Frame Site
  | .seed s t i=>⟨.seed s t i,[]⟩
  | .gate a=>a.frame

def PlantRow.admissible : PlantRow→Prop
  | .seed ..=>True
  | .gate a=>a.admissible

theorem PlantRow.output (key : Node) (r : PlantRow) : decodeSite (r.query key)=some r.frame.site := by
  cases r with
  | seed=>exact seed_site ..
  | gate a=>exact a.output

theorem PlantRow.ranked (a : PlantRow) (p) (m:p∈a.frame.inputs) : p.1.rank<a.frame.site.rank := by
  cases a with
  | seed=>cases m
  | gate g=>exact g.ranked p m

theorem PlantRow.same (key : Node) (a b : PlantRow) (w : V3.BlindCore.Table Site)
    (site : a.frame.site=b.frame.site) (l : a.frame.Matches w) (r : b.frame.Matches w) : a.query key=b.query key := by
  cases a with
  | gate a=>
    cases b with
    | gate b=>exact congrArg Physical.query (Physical.same_if_matched a b w site l r)
    | seed s t i=>cases a <;> cases site
  | seed s t i=>
    cases b with
    | gate b=>cases b <;> cases site
    | seed s' t' i'=>obtain ⟨rfl,rfl,rfl⟩:=Site.seed.inj site;rfl

noncomputable def pickPlant (key : Node) (q : Query) : Option PlantRow := by
  classical
  exact if hit:∃a : PlantRow,a.query key=q ∧ a.admissible then some hit.choose else none

def leanFrame (f : Frame Site) : V3.SecBlindGame.Frame Site := ⟨f.site,f.inputs⟩
noncomputable def plantDecode (key : Node) (q : Query) := (pickPlant key q).map (fun r=>leanFrame r.frame)

theorem plant_spec (key : Node) (q : Query) (f : V3.SecBlindGame.Frame Site) (hf : plantDecode key q=some f) :
    ∃r : PlantRow,r.query key=q ∧ r.admissible ∧ leanFrame r.frame=f := by
  obtain ⟨r,p,eq⟩:=Option.map_eq_some_iff.mp hf
  unfold pickPlant at p
  split at p
  next hit=>obtain rfl:=Option.some.inj p;exact ⟨_,hit.choose_spec.1,hit.choose_spec.2,eq⟩
  next=>cases p

def low (w : V3.SecPlanting.Words Site) : V3.BlindCore.Table Site:=fun s=>(w s).extractLsb' 0 129

theorem decoder_law (key : Node) (E : Finset Query) :
    V3.SecFinalTransfer.DecoderLaw E (plantDecode key) Site.rank low := by
  constructor
  · intro a b q f got earlier
    obtain ⟨r,_,_,rfl⟩:=plant_spec key q f got
    have labs (p) (m:p∈r.frame.inputs) : low a p.1=low b p.1 :=
      congrArg (fun w : BitVec 256=>w.extractLsb' 0 129) (earlier _ (r.ranked p m))
    constructor
    · intro known p m;exact labs p m ▸ known p m
    · intro known p m;exact (labs p m).symm ▸ known p m
  · intro w q q' f f' got got' same matchA matchB
    obtain ⟨a,eq,_,rfl⟩:=plant_spec key q f got
    obtain ⟨b,eq',_,rfl⟩:=plant_spec key q' f' got'
    exact Subtype.ext (eq.symm.trans ((PlantRow.same key a b (low w) same matchA matchB).trans eq'))

noncomputable def plantCircuit (key : Node) (E : Finset Query) : V3.SecPlanting.Circuit Site E :=
  V3.SecFinalTransfer.circuitOfDecoder E (plantDecode key) Site.rank low (decoder_law key E)

theorem uniform (key : Node) (E : Finset Query) {A : Type} (observe : V3.SecPlanting.Words E→ProbComp A) :
    𝒮[(($ᵗ V3.SecPlanting.Words E) >>= observe)]=
    𝒮[(($ᵗ (V3.SecPlanting.Words Site × V3.SecPlanting.Words E)) >>= fun w=>
      observe ((plantCircuit key E).overlay w.1 w.2))] := (plantCircuit key E).overlay_bind observe
end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.uniform
