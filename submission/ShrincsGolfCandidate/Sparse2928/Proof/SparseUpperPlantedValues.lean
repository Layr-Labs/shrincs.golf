import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperOverlay

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame V3.SecCodec PublicVerify PublicSign
open _root_.Sparse2928.Digits
set_option maxHeartbeats 850000
set_option maxRecDepth 8600

theorem plant_at (key : Node) (w : V3.SecPlanting.Words Site) (base : Hash) (r : PlantRow)
    (ok : r.admissible) (matched : r.frame.Matches (lowTable w)) :
    plantRef key w base (r.query key)=w r.frame.site := by
  unfold plantRef V3.SecBlindGame.reference
  rw [plant_decode_row key r ok]
  exact (if_pos (show (legacy r.frame).Matches (lowTable w) from matched)).trans (word_split w _).symm

theorem planted_seed (key : Node) (w : V3.SecPlanting.Words Site) (base : Hash) (l : Fin 4) (t : Word)
    (i : Fin 4096) (j : Fin (htL l)) (si : i.val<2^htH l) :
    plantRef key w base (Frames.seedRequest key 0 l i j.val t)=w (.seed l t i (lane l j)) :=
  plant_at key w base (.seed l t i (lane l j)) ⟨si,j.isLt⟩ (fun _ mem=>by cases mem)

noncomputable def seedBase (key : Node) (w : V3.SecPlanting.Words Site) (base : Hash) (q : Query) :=
  match choosePlant key q with
  | some (.seed l t i j)=>w (.seed l t i j)
  | _=>base q

theorem choose_spec (key : Node) (q : Query) (r : PlantRow) (chosen : choosePlant key q=some r) :
    r.query key=q ∧ r.admissible := by
  unfold choosePlant at chosen
  split at chosen
  next hit=>exact Option.some.inj chosen ▸ hit.choose_spec
  next=>cases chosen

theorem no_seed_gate (l : Fin 4) (t : Word) (i : Fin 4096) (j : Fin 32) (key : Node) :
    registered (Frames.seedRequest key 0 l i j t)=none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro f hit
  obtain ⟨a,eq,_,_⟩:=registered_spec _ _ hit
  have tag:some a.frame.site=some (.seed l t i j) :=
    a.output.symm.trans ((congrArg decodeSite eq).trans (seed_site key l t i j))
  cases a <;> cases tag

theorem plant_public (key : Node) (w : V3.SecPlanting.Words Site) (base : Hash) :
    plantRef key w base=reference registered (lowTable w) (highTable w) (seedBase key w base) := by
  classical
  funext q
  cases chosen:choosePlant key q with
  | none=>
    have no:registered q=none:=by
      apply Option.eq_none_iff_forall_not_mem.mpr
      intro f hf
      obtain ⟨gate,rfl,ok,_⟩:=registered_spec q f hf
      have existsRow : ∃ r : PlantRow,r.query key=gate.query ∧ r.admissible := ⟨.gate gate,rfl,ok⟩
      simp only [choosePlant,dif_pos existsRow] at chosen
      contradiction
    simp only [plantRef,V3.SecBlindGame.reference,plantDecode,chosen,Option.map_none,reference,no,seedBase]
  | some row=>
    obtain ⟨eq,ok⟩:=choose_spec key q row chosen
    subst q
    cases row with
    | seed l t i j=>
      have exactVal:=plant_at key w base (.seed l t i j) ok (fun _ good=>by cases good)
      have absent : registered (PlantRow.query key (.seed l t i j))=none:=no_seed_gate l t i j key
      rw [exactVal,reference,absent]
      simp only [seedBase,chosen]
      rfl
    | gate a=>
      have which : registered (PlantRow.query key (.gate a))=some a.frame:=registered_gate a ok
      rw [plantRef,V3.SecBlindGame.reference,plant_decode_row key (.gate a) ok,reference,which]
      change (if a.frame.Matches (lowTable w) then _ else base a.query)=
        (if a.frame.Matches (lowTable w) then _ else seedBase key w base a.query)
      have residual : seedBase key w base a.query=base a.query:=by unfold seedBase;change choosePlant key a.query=some (.gate a) at chosen;rw [chosen]
      rw [residual]
      rfl

theorem wide_answer (y : BitVec 256) : (fullLabel (loNode129 y)).Matches (y.extractLsb' 0 129) := by
  change y.extractLsb' 0 129=flatten (loNode129 y)
  exact ((flatten_encode _).trans (encodeNode129_loNode129 y)).symm

theorem low_answer (y : BitVec 256) : (siblingLabel (Frames.asWide (loNode y))).Matches (y.extractLsb' 0 129) := by
  change (y.extractLsb' 0 129).extractLsb' 0 128 = encodeNode (loNode y)
  rw [encodeNode_loNode]
  apply BitVec.eq_of_getLsbD_eq
  intro j bound
  simp only [BitVec.getLsbD_extractLsb',bound,Nat.zero_add,decide_true,Bool.true_and,show j<129 by omega]

theorem planted_walk (w : V3.SecPlanting.Words Site) (h : Hash)
    (gates : ∀ a : Gate,a.admissible→a.frame.Matches (lowTable w)→h a.query=w a.frame.site)
    (l : Fin 4) (t : Word) (i : Fin 4096) (j : Fin (htL l)) (si : i.val<2^htH l)
    (k n : Nat) (x : Node129) (bound : k+n≤htW l-1)
    (matchInput : (fullLabel x).Matches (lowTable w (chainPos l t i (lane l j) k))) :
    (fullLabel (Frames.walk h 0 l i j.val t k x n)).Matches (lowTable w (chainPos l t i (lane l j) (k+n))) := by
  induction n generalizing k x with
  | zero=>exact matchInput
  | succ n ih=>
    let offset : Fin 128:=⟨k,by have:=(stepBound l).1;omega⟩
    let a:=Gate.step l t i (lane l j) offset x
    have eq:=chainPos_small l t i (lane l j) k offset.isLt
    rw [eq] at matchInput
    have good : a.frame.Matches (lowTable w) := by
      intro p hp
      change p∈[_] at hp;obtain rfl:=List.mem_singleton.mp hp;exact matchInput
    have applied:=gates a ⟨si,j.isLt,by change k<htW l-1;omega⟩ good
    have next : (fullLabel (loNode129 (h a.query))).Matches (lowTable w (chainPos l t i (lane l j) (k+1))) := by
      rw [chainPos_succ _ _ _ _ _ (by have:=(stepBound l).1;omega),applied]
      exact wide_answer _
    rw [show k+(n+1)=k+1+n by omega]
    exact ih (k+1) (loNode129 (h a.query)) (by omega) next

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.plant_public
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.planted_walk
