import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointAccepted
namespace ShrincsGolfCandidate.Sparse2928.JointSecurity
open ShrincsGolf OracleSpec V3.Requests V3.SparseBlindGame V3.BlindCore
set_option maxHeartbeats 850000
set_option maxRecDepth 9000
variable {D E : Type}

abbrev Site := LowerSecurity.Site ⊕ UpperSecurity.Site
abbrev injectPair (f : D→E) (a : D×Label) : E×Label := (f a.1,a.2)
def injectFrame (f : D→E) (a : Frame D) : Frame E := ⟨f a.site,a.inputs.map (injectPair f)⟩
def injectInspection (f : D→E) : Inspection D→Inspection E
  | .known=>.known
  | .different=>.different
  | .guess x v=>.guess (f x) v

theorem inspect_lift (f : D→E) (seen : Record E) (xs : List (D×Label)) :
    inspect seen (xs.map (injectPair f))=injectInspection f (inspect (fun d=>seen (f d)) xs) := by
  induction xs with
  | nil=>rfl
  | cons p xs ih=>
    obtain ⟨d,x⟩:=p
    cases located:seen (f d) with
    | none=>simp [injectPair,inspect,located,injectInspection]
    | some y=>by_cases matched:x.Matches y <;> simp [injectPair,inspect,located,matched,ih,injectInspection]

theorem pair_lift (f : D→E) (inj : Function.Injective f) (seen : Record E) (xs : List (D×Label))
    (hidden : HiddenPair (fun d=>seen (f d)) xs) : HiddenPair seen (xs.map (injectPair f)) := by
  obtain ⟨a,b,m,n,distinct,left,right⟩:=hidden
  exact ⟨injectPair f a,injectPair f b,List.mem_map.mpr ⟨_,m,rfl⟩,List.mem_map.mpr ⟨_,n,rfl⟩,
    fun e=>distinct (inj e),left,right⟩

theorem ready_lift (f : D→E) (inj : Function.Injective f) (q : Query) (seen : Record E) (a : Frame D)
    (ready : BindingReady q (fun d=>seen (f d)) a) : BindingReady q seen (injectFrame f a) := by
  intro d v eq
  change inspect seen (a.inputs.map (injectPair f))=.guess d v at eq
  rw [inspect_lift] at eq
  cases e:inspect (fun d=>seen (f d)) a.inputs with
  | known=>rw [e] at eq;cases eq
  | different=>rw [e] at eq;cases eq
  | guess x val=>
    rw [e] at eq
    obtain ⟨rfl,rfl⟩:=Inspection.guess.inj eq
    have yes:=ready x val e
    cases h:wideOutput q with
    | true=>simpa only [h,if_true] using yes
    | false=>
      simp only [h,Bool.false_eq_true,if_false] at yes ⊢
      exact pair_lift f inj seen a.inputs yes

theorem matches_lift (f : D→E) (w : Table E) (a : Frame D) :
    (injectFrame f a).Matches w ↔ a.Matches (fun d=>w (f d)) := by
  constructor
  · intro known p m;exact known (injectPair f p) (List.mem_map.mpr ⟨_,m,rfl⟩)
  · intro known p m
    obtain ⟨v,yes,rfl⟩:=List.mem_map.mp m
    exact known v yes

def jointLow (l : LowerWords) (u : UpperWords) : Table Site := Sum.elim (LowerSecurity.low l) (UpperSecurity.lowTable u)
def jointHigh (l : LowerWords) (u : UpperWords) : HighTable Site := Sum.elim (LowerSecurity.highTable l) (UpperSecurity.highTable u)

noncomputable def registered (q : Query) : Option (Frame Site) :=
  match LowerSecurity.monitorFrame q with
  | some f=>some (injectFrame Sum.inl f)
  | none=>(UpperSecurity.registered q).map (injectFrame Sum.inr)

theorem lower_registered (q : Query) (f : Frame LowerSecurity.Site) (m : LowerSecurity.monitorFrame q=some f) :
    registered q=some (injectFrame Sum.inl f) := by simp only [registered,m]

theorem upper_alone (q : Query) (f : Frame UpperSecurity.Site) (m : UpperSecurity.registered q=some f) :
    LowerSecurity.monitorFrame q=none := by
  cases lower:LowerSecurity.monitorFrame q with
  | none=>rfl
  | some b=>rw [LowerSecurity.monitor_disjoint q b lower] at m;cases m

theorem upper_registered (q : Query) (f : Frame UpperSecurity.Site) (m : UpperSecurity.registered q=some f) :
    registered q=some (injectFrame Sum.inr f) := by simp only [registered,upper_alone q f m,m,Option.map_some]

theorem frame_cases (q : Query) (f : Frame Site) (got : registered q=some f) :
    (∃a,LowerSecurity.monitorFrame q=some a ∧ f=injectFrame Sum.inl a) ∨
    (∃a,UpperSecurity.registered q=some a ∧ f=injectFrame Sum.inr a) := by
  cases l:LowerSecurity.monitorFrame q with
  | some a=>exact Or.inl ⟨a,rfl,Option.some.inj (got.symm.trans (lower_registered q a l))⟩
  | none=>
    cases u:UpperSecurity.registered q with
    | some a=>exact Or.inr ⟨a,rfl,Option.some.inj (got.symm.trans (upper_registered q a u))⟩
    | none=>simp only [registered,l,u,Option.map_none] at got;cases got

def Scope {I : Type} (past : I→SampleTape.Fields) (hist : List UpperSecurity.Issued) : Site→Prop :=
  Sum.elim (LowerSecurity.Visible past) (UpperSecurity.Visible hist)

def Synchronized {I : Type} (past : I→SampleTape.Fields) (hist : List UpperSecurity.Issued) (seen : Record Site) :=
  ∀s,seen s=none ↔ ¬Scope past hist s
end ShrincsGolfCandidate.Sparse2928.JointSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.ready_lift
