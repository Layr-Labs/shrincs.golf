import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointReference
import ShrincsGolfCandidate.Sparse2928.Proof.SparseBlindSigning
namespace ShrincsGolfCandidate.Sparse2928.JointSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame V3.BlindCore
set_option maxHeartbeats 300000
set_option maxRecDepth 6000

theorem lower_tag (a : LowerSecurity.Physical) : _root_.Sparse2928.tag a.query=0 := by
  rw [UpperSecurity.tag_fields,a.fields]
  cases a <;> rfl

theorem pick_lower_off (key : Node) (q : Query) (off0 : _root_.Sparse2928.tag q≠0)
    (off1 : _root_.Sparse2928.tag q≠1) : LowerSecurity.pickPlant key q=none := by
  cases chosen:LowerSecurity.pickPlant key q with
  | none=>rfl
  | some row=>
    obtain ⟨eq,_⟩:=LowerSecurity.choose_spec key q row chosen
    subst q
    cases row with
    | gate a=>exact (off0 (lower_tag a)).elim
    | seed s addr i=>
      have hd:=UpperSecurity.fields_seed key 1 s i 0 addr (by decide) (by omega) (by omega) (by decide)
      exact (off1 ((UpperSecurity.tag_fields _).trans (congrArg UpperSecurity.Fields.tag hd))).elim

theorem lower_off (key : Node) (l : LowerWords) (base : Hash) (q : Query)
    (off0 : _root_.Sparse2928.tag q≠0) (off1 : _root_.Sparse2928.tag q≠1) :
    @Eq (BitVec 256) (LowerSecurity.plantRef key l base q) (base q) := by
  simp only [LowerSecurity.plantRef,V3.SecBlindGame.reference,LowerSecurity.plantDecode,
    pick_lower_off key q off0 off1,Option.map_none]

theorem hybrid_off (key : Node) (l : LowerWords) (u : UpperWords) (base : Hash) (q : Query)
    (off0 : _root_.Sparse2928.tag q≠0) (off1 : _root_.Sparse2928.tag q≠1) :
    @Eq (BitVec 256) (hybrid key l u base q) (base q) :=
  (UpperSecurity.plant_off _ _ _ _ off0 off1).trans (lower_off _ _ _ _ off0 off1)

theorem registered_ordinary (q : Query) (off : _root_.Sparse2928.tag q≠0) : registered q=none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro f hit
  rcases frame_cases q f hit with ⟨a,got,_⟩|⟨a,got,_⟩
  · obtain ⟨g,rfl,_,_⟩:=LowerSecurity.monitor_spec q a got;exact off (lower_tag g)
  · obtain ⟨g,rfl,_,_⟩:=UpperSecurity.registered_spec q a got;exact off g.actual_zero_tag

theorem seed_ordinary (key : Node) (l : LowerWords) (u : UpperWords) (base : Hash) (q : Query)
    (off0 : _root_.Sparse2928.tag q≠0) (off1 : _root_.Sparse2928.tag q≠1) :
    @Eq (BitVec 256) (seedResidual key l u base q) (base q) := by
  have eq:=hybrid_off key l u base q off0 off1
  rw [as_reference] at eq
  simpa only [reference,registered_ordinary q off0] using eq

theorem actual_bill {I : Type} (g : Table Site) (hi : HighTable Site) (q : Query)
    (s : State Site) (past : I→SampleTape.Fields) (hist : List UpperSecurity.Issued)
    (sync : Synchronized past hist s.seen) (out : (BitVec 256×State Site)×Nat)
    (ran : out∈support (billed g (request registered hi q s))) :
    invoice out ≤ if _root_.Sparse2928.tag q=0 then risk+unitRisk else 0 := by
  by_cases hit:_root_.Sparse2928.tag q=0
  · have b:=public_request_risk g hi q s past hist sync out ran
    simpa only [UpperSecurity.legacy_tag,←UpperSecurity.tag_fields,hit,Nat.zero_mod,if_true] using b
  · have off:=registered_ordinary q hit
    have b:=request_bill registered g hi q s out (fun f hf=>False.elim (by rw [off] at hf;cases hf)) ran
    simp only [off,Option.isSome_none,Bool.false_eq_true,if_false,Nat.le_zero] at b
    rw [invoice,b,Nat.cast_zero,zero_mul,if_neg hit]

end ShrincsGolfCandidate.Sparse2928.JointSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.actual_bill
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.seed_ordinary
