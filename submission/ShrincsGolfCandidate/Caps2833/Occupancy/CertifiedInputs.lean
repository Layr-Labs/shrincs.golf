import ShrincsGolfCandidate.Caps2833.Occupancy.FieldEnvelope
import ShrincsGolfCandidate.Caps2833.Occupancy.PoolInvoice
import ShrincsGolfCandidate.Caps2833.Occupancy.PhysicalThin
import ShrincsGolfCandidate.Caps2833.Occupancy.GridPairs
import ShrincsGolfCandidate.Caps2833.Occupancy.RowWeights

set_option Elab.async false

section
namespace F5Caps2833.Occupancy.Tape
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccFirewall
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccDP
open F5Caps2833.WeightedMass F5Caps2839.BiasedLaw
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Classical
private def naturalSite (r:Bool):Site:=if r then (124,0) else (0,0)
private theorem site_for (r:Bool):siteRoute (naturalSite r)=r:=by cases r <;> rfl
theorem curve_from_program (r:Bool) (q:Nat) (localRows:Replay.Quotients r) :
 loadCurve r q ≤ pricedLoad r q := by
   let p:=naturalSite r
   have hr:siteRoute p=r:=site_for r
   have g:Replay.Quotients (siteRoute p):=hr ▸ localRows
   have h:=field_cost_envelope (I:=Fin q) p g
   change fieldCost (I:=Fin q) p (physicalFields p) ≤ pricedLoad (siteRoute p) (Fintype.card (Fin q)) at h
   rw [local_curve,Fintype.card_fin,hr] at h
   exact h
def tableTriple (r:Bool) (q:Nat) : Nat×Nat×Nat :=
 if r then (atN Sixteen.inside q,atN Sixteen.lower q,atN Sixteen.upper q)
 else (atN Eight.inside q,atN Eight.lower q,atN Eight.upper q)
private theorem from_table (r:Bool) (q:Nat) (hq:q≤67) (e:Replay.invoice3 r q=tableTriple r q) :
 pricedLoad r q=(if r then four Sixteen.inside Sixteen.lower Sixteen.upper q else four Eight.inside Eight.lower Eight.upper q) := by
   unfold pricedLoad;rw [e]
   have b:atN pBUArr q=pBUHi q:=pBUArr_spec hq
   cases r <;> simp only [tableTriple,Bool.false_eq_true,↓reduceIte,four,b]
def anchorMember (r:Bool) (q:Nat):Prop:=q∈(if r then Thin.anchorsSixteen else Thin.anchorsEight)
private theorem within (r:Bool) (q:Nat) (mem:anchorMember r q):q≤67:=by
  have check: ((if r then Thin.anchorsSixteen else Thin.anchorsEight).all (fun n=>decide (n≤67)))=true :=by cases r <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check q mem)

/-- Numeric inputs only: physical row prices and the 55 specified evaluations of the three
integer matrix recurrences. All adaptive-history selection and site accounting are supplied
by the actual physical monitor, including repeated receipts and fresh raw 256-bit queries. -/
theorem selected_price_of_numeric
 (pick:(Fin life→Hit)→BitVec 256→List Receipt) (sub:∀h u,pick h u⊆pool life h)
 (localRows:∀r,Replay.Quotients r)
 (matrix:∀r q,anchorMember r q→1<q→Replay.invoice3 r q=tableTriple r q) :
 umean (Fin life→Hit) (selectedCharge pick)≤F5Caps2833.Fees.parentFee*F5Caps2833.Fees.occupancy/1390 := by
  apply (selected_fresh pick sub).trans
  rw [←physical_challenge_eq]
  apply physical_price_of_remaining
  · intro q e h
    exact (curve_from_program false q (localRows false)).trans_eq (from_table false q (within false q e) (matrix false q e h))
  · intro q e h
    exact (curve_from_program true q (localRows true)).trans_eq (from_table true q (within true q e) (matrix true q e h))
#print axioms curve_from_program
#print axioms selected_price_of_numeric
end
end F5Caps2833.Occupancy.Tape
end

section
namespace F5Caps2833.Occupancy.Replay
open ShrincsGolfCandidate.F5_2871.OccFirewall
set_option autoImplicit false
noncomputable section
open Classical
theorem mean_le_one {Y:Type} [Fintype Y] (f:Y→ℚ) (hf:∀y,f y≤1) : umean Y f≤1 := by
   by_cases h:Fintype.card Y=0
   · unfold umean;simp [h]
   · haveI : Nonempty Y:=Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h)
     calc _ ≤ umean Y (fun _=>1):=umean_mono hf
          _ = 1:=umean_const Y _
#print axioms mean_le_one
end
end F5Caps2833.Occupancy.Replay
end

section
namespace F5Caps2833.Occupancy.Replay
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccFirewall
open ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccLocal
open Round
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
theorem guard_cutoffs {X:Type} [Fintype X] [Nonempty X] (s:GuardShape) (hn:1≤s.depth)
 (g:X→Coordinate s→Nat) (a:Array Nat)
 (small:∀ (l:Edge s) (H O:Type) [Fintype H] [Fintype O],
    0<Fintype.card H→Fintype.card H+Fintype.card O≤12→
    umean (X × (H→X) × (O→{x:Edge s // x≠l} × X)) (fun p=>
      if (∀j:Coordinate s,(∃h:H,hitG g p.1 (p.2.1 h) j) ∨ (∃o:O,otherG g l p.1 (p.2.2 o) j))
      then (1:ℚ) else 0) ≤ interp (gu a (Fintype.card H+Fintype.card O) (Fintype.card H))) :
 GuardLocal s g (gu a) := by
   intro l H O _ _
   by_cases z:Fintype.card H=0
   · have no:IsEmpty H:=Fintype.card_eq_zero_iff.mp z
     rw [gu,if_pos z]
     calc _=umean _ (fun _=>0) := by
             apply umean_congr;intro p
             apply if_neg
             intro all
             rcases all ⟨s.depth,Nat.lt_succ_self _⟩ with ⟨h,_⟩|⟨o,other⟩
             · exact no.false h
             · simpa only [otherG,↓reduceIte] using other
          _ ≤ _ :=by unfold umean interp;simp
   · by_cases limited:Fintype.card H+Fintype.card O≤12
     · exact small l H O (Nat.pos_of_ne_zero z) limited
     · rw [gu,if_neg z,if_neg limited,cutoff_one_price];apply mean_le_one;intro x;split <;> norm_num
#print axioms guard_cutoffs
end
end F5Caps2833.Occupancy.Replay
end

section
namespace F5Caps2833.Occupancy.Replay
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccFirewall
open ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccLocal
open Round
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
theorem ordinary_cutoffs {X:Type} [Fintype X] (g:X→Fin 4→Nat) (a:Array Nat)
 (small:∀ (l:Fin 16) (H O U:Type) [Fintype H] [Fintype O] [Fintype U],
    Fintype.card H+Fintype.card O≤10→Fintype.card U≤24→
    umean (X × (((H → X) × (O → {x : Fin 16 // x ≠ l} × X)) × (U → {x : Fin 16 // x ≠ l}))) (fun p =>
      if (∀ d : Fin 4, (∃ h : H, hit g p.1 (p.2.1.1 h) d) ∨
          (∃ o : O, other g l p.1 (p.2.1.2 o) d) ∨ crossCoversBlock l p.2.2 d)
      then (1:ℚ) else 0) ≤ interp (gl a (Fintype.card H) (Fintype.card O) (Fintype.card U))) :
 OrdinaryLocal g (gl a) := by
   intro l H O U _ _ _
   by_cases h:Fintype.card H+Fintype.card O≤10 ∧ Fintype.card U≤24
   · exact small l H O U h.1 h.2
   · rw [gl,if_neg h,cutoff_one_price]
     apply mean_le_one;intro x;split <;> norm_num

#print axioms ordinary_cutoffs
end
end F5Caps2833.Occupancy.Replay
end

section

end

section
namespace F5Caps2833.Occupancy.Replay
open F5Caps2833.Occupancy ShrincsGolfCandidate.Caps2833.Forest.Rows
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccFirewall
open ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccNumeric
open ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.OccDP
open Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
abbrev OS (r:Bool) (j:Fin 12) (b:Bin r j) (d:Fin 4) := binDigit r j b d.val
abbrev GS (r:Bool) (j:Fin 12) {s:GuardShape} (b:Bin r j) (d:Coordinate s) := binDigit r j b d.val
def local3 (r:Bool) (j:Fin 12) (l:Fin 16) (v o u:Nat) : ℚ :=
 let numerator:=weighted3 (fun b:Bin r j=>expected r j.val b.val) (Round.hit (OS r j)) (Round.other (OS r j) l)
   (fun s=>(pCrossL4DP (maskOfFinset4 s) 24).getD u 0) v o
 (numerator:ℚ)/((rankCount j.val:ℚ)^(v+o+1)*15^(o+u))
def local2 (r:Bool) (j:Fin 12) (s:GuardShape) (l:Edge s) (v o:Nat) : ℚ :=
 let numerator:=weighted2 (fun b:Bin r j=>expected r j.val b.val) (Round.hitG (GS r j)) (Round.otherG (GS r j) l) v o
 (numerator:ℚ)/((rankCount j.val:ℚ)^(v+o+1)*(2^s.depth-1:Nat)^o)

private theorem normalized_indicator {p q:Prop} (dp:Decidable p) (dq:Decidable q) (e:p↔q):
 @ite ℚ p dp 1 0=@ite ℚ q dq 1 0 := by
   cases dp with
   | isTrue hp=>cases dq with
                | isTrue hq=>rfl
                | isFalse hq=>exact False.elim (hq (e.1 hp))
   | isFalse hp=>cases dq with
                 | isTrue hq=>exact False.elim (hp (e.2 hq))
                 | isFalse hq=>rfl

theorem cells_to_ordinary [TableCorrect] (r:Bool) (j:Fin 12) (a:Array Nat)
 (checks:∀l v o u,v+o≤10→u≤24→local3 r j l v o u ≤ interp (gl a v o u)) :
 Round.OrdinaryLocal (fun (t:DrawRank j) (d:Fin 4)=>digit r j.val t.val d.val) (gl a) := by
   apply ordinary_cutoffs
   intro l H O U _ _ _ bounded ext
   let c:=fun s:Finset (Fin 4)=>(pCrossL4DP (maskOfFinset4 s) 24).getD (Fintype.card U) 0
   have h:=weightedLocal3 H O U (wordBin r j) _ (wordBin_freq r j) (Round.hit (OS r j)) (Round.other (OS r j) l)
     (fun f:(U→{x:Fin 16 //x≠l})=>crossCoversBlock l f) c (fun s=>by
       apply Eq.trans _ (card_nonSurj_L4 l s 24 ext)
       apply congrArg Finset.card
       ext f
       simp only [Finset.mem_filter,Finset.mem_univ,true_and])
   have ce:Fintype.card {x:Fin 16 //x≠l}=15:=by
      rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_unique]
   have cn:Fintype.card (DrawRank j)=rankCount j.val:=(Fintype.card_fin _).trans (count_is_width j)
   apply le_trans _ (checks l _ _ _ bounded ext)
   apply le_of_eq
   simp only [local3,Round.hit,Round.other,OS,physical_draw,ce,cn,c,Nat.cast_ofNat] at h ⊢
   apply Eq.trans _ h
   apply umean_congr;intro x
   apply normalized_indicator
   constructor <;> intro ok d <;> exact ok d

theorem cells_to_guard [TableCorrect] (r:Bool) (j:Fin 12) (s:GuardShape) (hn:1≤s.depth) (a:Array Nat)
 (checks:∀l v o,0<v→v+o≤12→local2 r j s l v o ≤ interp (gu a (v+o) v)) :
 Round.GuardLocal s (fun (t:DrawRank j) (d:Coordinate s)=>digit r j.val t.val d.val) (gu a) := by
   apply guard_cutoffs s hn
   intro l H O _ _ positive bounded
   have h:=weightedLocal2 H O (wordBin r j) _ (wordBin_freq r j) (Round.hitG (GS r j)) (Round.otherG (GS r j) l)
   have ce:Fintype.card {x:Edge s //x≠l}=2^s.depth-1:=by
      rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_unique]
   have cn:Fintype.card (DrawRank j)=rankCount j.val:=(Fintype.card_fin _).trans (count_is_width j)
   apply le_trans _ (checks l _ _ positive bounded)
   apply le_of_eq
   simpa only [local2,Round.hitG,Round.otherG,GS,physical_draw,ce,cn] using h
#print axioms cells_to_ordinary
#print axioms cells_to_guard
end
end F5Caps2833.Occupancy.Replay
end

section
namespace F5Caps2833.Occupancy.Replay
open F5Caps2833.Occupancy ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccNumeric
open ShrincsGolfCandidate.F5_2871.OccOwner
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

/-- Finite comparisons over the actual physical CDFs. The ordinary and guarded
external edge contributions have already absorbed the complete off-rectangle answer. -/
structure ScalarInputs (r:Bool) :Prop where
 ordinary:∀j:Fin 12,IsOrd j.val→∀l:Nibble,∀v o u,v+o≤10→u≤24→
   local3 r j l v o u ≤ interp (gl (row r j.val) v o u)
 middle:∀l:Edge shapeG,∀v o,0<v→v+o≤12→
   local2 r 5 shapeG l v o ≤ interp (gu (row r 5) (v+o) v)
 terminal:∀l:Edge shapeL,∀v o,0<v→v+o≤12→
   local2 r 11 shapeL l v o ≤ interp (gu (row r 11) (v+o) v)

theorem scalar_sound [TableCorrect] (r:Bool) (x:ScalarInputs r) :Quotients r where
 ordinary j hj:=by
   have h:j<12:=by rcases hj with h|h <;> omega
   exact cells_to_ordinary r ⟨j,h⟩ (row r j) (x.ordinary ⟨j,h⟩ hj)
 guard5:=cells_to_guard r 5 shapeG (by decide) (row r 5) x.middle
 guard11:=cells_to_guard r 11 shapeL (by decide) (row r 11) x.terminal

#print axioms scalar_sound
end
end F5Caps2833.Occupancy.Replay
end

section
namespace F5Caps2833.Occupancy.Replay
open F5Caps2833.Occupancy ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccNumeric
open ShrincsGolfCandidate.F5_2871.OccOwner
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

theorem ordinary_edge (r:Bool) (j:Fin 12) (l k:Nibble) (v o u:Nat) :
 local3 r j l v o u=local3 r j k v o u := by
   simp only [local3,ordinary_moments]
theorem guard_edge (r:Bool) (j:Fin 12) (last:Bool) (l k:Edge (guardShape last)) (v o:Nat):
 local2 r j (guardShape last) l v o=local2 r j (guardShape last) k v o := by
   simp only [local2,guard_moments last]

/-- Every checked scalar is needed at one leaf only. All other physical leaf labels
are related by the corresponding sibling partition with the same child multiplicities. -/
theorem one_edge_inputs (r:Bool)
 (ord:∀j:Fin 12,IsOrd j.val→∀v o u,v+o≤10→u≤24→
    local3 r j 0 v o u ≤ interp (gl (row r j.val) v o u))
 (mid:∀v o,0<v→v+o≤12→local2 r 5 shapeG 0 v o ≤ interp (gu (row r 5) (v+o) v))
 (last:∀v o,0<v→v+o≤12→local2 r 11 shapeL 0 v o ≤ interp (gu (row r 11) (v+o) v)) : ScalarInputs r where
 ordinary j hj l v o u h e:=(le_of_eq (ordinary_edge r j l 0 v o u)).trans (ord j hj v o u h e)
 middle l v o h e:=(le_of_eq (guard_edge r 5 false l 0 v o)).trans (mid v o h e)
 terminal l v o h e:=(le_of_eq (guard_edge r 11 true l 0 v o)).trans (last v o h e)

#print axioms one_edge_inputs
end
end F5Caps2833.Occupancy.Replay
end

section
namespace F5Caps2833.Occupancy.Grid
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical

def mask5 (s:Finset (Fin 5)):Nat:= ∑ i∈s,2^i.val
theorem select4 (s:Finset (Fin 4)):selected (maskOfFinset4 s)=s:=by revert s;decide +kernel
theorem select5 (s:Finset (Fin 5)):selected (mask5 s)=s:=by revert s;decide +kernel
theorem ordinary_band (i:Fin 4):band 4 i=2^(3-i.val):=by revert i;decide +kernel
theorem middle_band (i:Coordinate shapeG):band 4 i=(if i.val=shapeG.depth then 0 else 2^(shapeG.depth-1-i.val)):=by revert i;decide +kernel
theorem terminal_band (i:Coordinate shapeL):band 3 i=(if i.val=shapeL.depth then 0 else 2^(shapeL.depth-1-i.val)):=by revert i;decide +kernel
def extract (packed width side v o:Nat):Nat:=let b:=2^width;((packed/(b^side)^o%(b^side))/b^v)%b
def slot (r:Bool) (j:Fin 12) (mask v o:Nat):Nat:=
 extract (measured r j.val (axes r j) (depthOf j) mask (widthOf j) (sideOf j)) (widthOf j) (sideOf j) v o

theorem packed_moment [TableCorrect] (r:Bool) (j:Fin 12) (mask v o:Nat) (hv:v<sideOf j) (ho:o<sideOf j):
 slot r j mask v o=Moments.moment (cellMass r j) (firstCount r j mask) (siblingCount r j (depthOf j) mask) v o:=
 measured_moment r j mask v o hv ho
#print axioms select4
#print axioms select5
#print axioms packed_moment
end
end F5Caps2833.Occupancy.Grid
end

section
namespace F5Caps2833.Occupancy.Grid.Table.Cross
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.OccNumeric
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section
open Classical
def row0_0 : Array Nat := #[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem first : tab 25 (fun z=>if z=0 then 1 else 0)=row0_0:=by decide +kernel
def row1_0:Array Nat:=#[1,8,64,512,4096,32768,262144,2097152,16777216,134217728,1073741824,8589934592,68719476736,549755813888,4398046511104,35184372088832,281474976710656,2251799813685248,18014398509481984,144115188075855872,1152921504606846976,9223372036854775808,73786976294838206464,590295810358705651712,4722366482869645213696]
private theorem step1_0:pCrossStep 8 false 24 row0_0=row1_0:=by decide +kernel
def row1_1:Array Nat:=#[1,8,64,512,4096,32768,262144,2097152,16736896,132766208,1043501824,8110932992,62307508096,473163458048,3554861768704,26449937580032,195119050093696,1428626894156288,10392464368278784,75178027615542272,541229499647629696,3880527898060348928,27725445389576088064,197500183956321523712,1403293346246162452096]
private theorem step1_1:pCrossStep 8 true 24 row0_0=row1_1:=by decide +kernel
def row2_0:Array Nat:=#[1,12,144,1728,20736,248832,2985984,35831808,429981696,5159780352,61917364224,743008370688,8916100448256,106993205379072,1283918464548864,15407021574586368,184884258895036416,2218611106740436992,26623333280885243904,319479999370622926848,3833759992447475122176,46005119909369701466112,552061438912436417593344,6624737266949237011120128,79496847203390844133441536]
private theorem step2_0:pCrossStep 4 false 24 row1_0=row2_0:=by decide +kernel
def row2_1:Array Nat:=#[1,12,144,1728,20736,248832,2985984,35831808,429941376,5156877312,61800033024,739495692288,8829216210816,105113060232192,1247070645540864,14737924038279168,173446990557181056,2032431864872297472,23712008120460981504,275453784982367336448,3186491476161474804096,36714495046920091057152,421419360903268849426944,4819956406719191570608128,54944812915800396085431936]
private theorem step2_1:pCrossStep 4 false 24 row1_1=row2_1:=by decide +kernel
def row2_2:Array Nat:=#[1,12,144,1728,20712,247632,2949864,34983408,412845192,4847254992,56623094184,658180986288,7614712176072,87708556075152,1006108457641704,11497372833952368,130929525232985352,1486245040982156112,16822033396647440424,189895653476274297648,2138477720061860905032,24029452361521835065872,269476294179798651178344,3016582429689200787718128,33713274109055064773087112]
private theorem step2_2:pCrossStep 4 true 24 row1_0=row2_2:=by decide +kernel
def row2_3:Array Nat:=#[1,12,144,1728,20712,247632,2949864,34983408,412804872,4844351952,56505762984,654668307888,7528306940232,85865773053072,970873437020904,10879274597997168,120812920828518792,1329774591545734992,14512491773163363624,157110146307840787248,1688086828796763012552,18011865564394734941712,190960777836495387831144,2012770213418395391494128,21102847708765168478293512]
private theorem step2_3:pCrossStep 4 true 24 row1_1=row2_3:=by decide +kernel
def row3_0:Array Nat:=#[1,14,196,2744,38416,537824,7529536,105413504,1475789056,20661046784,289254654976,4049565169664,56693912375296,793714773254144,11112006825558016,155568095557812224,2177953337809371136,30491346729331195904,426878854210636742656,5976303958948914397184,83668255425284801560576,1171355575953987221848064,16398978063355821105872896,229585692886981495482220544,3214199700417740936751087616]
private theorem step3_0:pCrossStep 2 false 24 row2_0=row3_0:=by decide +kernel
def row3_1:Array Nat:=#[1,14,196,2744,38416,537824,7529536,105413504,1475748736,20657417984,289072005376,4042779313664,56486319734656,788176357170944,10978587254473216,152598688797492224,2115909370326914176,29259965860129512704,403459115473630349056,5546534458462648093184,76017612272290589735296,1038660527408003250539264,14148656981886359351888896,192162707867278581367660544,2602415693607500904436326016]
private theorem step3_1:pCrossStep 2 false 24 row2_1=row3_1:=by decide +kernel
def row3_2:Array Nat:=#[1,14,196,2744,38392,536384,7477576,103951904,1440468232,19891106144,273679480456,3751838034464,51249451307272,697632042670304,9464994089836936,128010435286507424,1726159802816789512,23211785151079904864,311321297376487035016,4165437527071705066784,55608295124568587058952,740828396614616002425824,9850597875892160959522696,130748919024977992890448544,1732620928980367430664579592]
private theorem step3_2:pCrossStep 2 false 24 row2_2=row3_2:=by decide +kernel
def row3_3:Array Nat:=#[1,14,196,2744,38392,536384,7477576,103951904,1440427912,19887477344,273496830856,3745052178464,51042337668232,692143442753504,9334407813216136,125157847436395424,1668023950950537352,22093050490356224864,290803803970745921416,3804165964269486634784,49464524556554467163272,639428443644899408371424,8219847088116083454754696,105107466622409166583888544,1337317148623893147517433992]
private theorem step3_3:pCrossStep 2 false 24 row2_3=row3_3:=by decide +kernel
def row3_4:Array Nat:=#[1,14,194,2666,36386,493754,6667634,89665226,1201479746,16049218394,213799619474,2841312417386,37680069796706,498757007805434,6590834306849714,86964764453595146,1145948959471323266,15082220732022238874,198287480623029542354,2604360581380269294506,34176167557314123755426,448123938237531083942714,5871616316997273792721394,76883073559876995722971466,1006104693545350181409749186]
private theorem step3_4:pCrossStep 2 true 24 row2_0=row3_4:=by decide +kernel
def row3_5:Array Nat:=#[1,14,194,2666,36386,493754,6667634,89665226,1201439426,16045589594,213620598674,2834885812586,37492076304866,493998526077434,6482725499643314,84706013328564746,1101802438826536706,14264950380082597274,183820744678049241554,2357710173905148481706,30102312671910274918946,382636857283401437069114,4843189062272172763153394,61055527998174799057243466,766770662654480949504715586]
private theorem step3_5:pCrossStep 2 true 24 row2_1=row3_5:=by decide +kernel
def row3_6:Array Nat:=#[1,14,194,2666,36362,492314,6616394,88259066,1168608362,15360774554,200493155594,2599383812666,33488091816362,428880809573594,5462487670840394,69220039465561466,873041747186736362,10963925107550481434,137145435817933734794,1709333552672388577466,21234286949409106104362,262989669604074830730074,3248212682673248333742794,40018426910602541832092666,491905178522226610138176362]
private theorem step3_6:pCrossStep 2 true 24 row2_2=row3_6:=by decide +kernel
def row3_7:Array Nat:=#[1,14,194,2666,36362,492314,6616394,88259066,1168568042,15357145754,200314134794,2592957207866,33300577326122,424172144011994,5357124979806794,67068953530163066,832278528845130602,10237515109117963034,124847882307098560394,1509946410041198900666,18117861325854951501482,215781616244585450710874,2552088843193527711803594,29989439692705766472476666,350306606359598527541558762]
private theorem step3_7:pCrossStep 2 true 24 row2_3=row3_7:=by decide +kernel
def row4_0:Array Nat:=#[1,15,225,3375,50625,759375,11390625,170859375,2562890625,38443359375,576650390625,8649755859375,129746337890625,1946195068359375,29192926025390625,437893890380859375,6568408355712890625,98526125335693359375,1477891880035400390625,22168378200531005859375,332525673007965087890625,4987885095119476318359375,74818276426792144775390625,1122274146401882171630859375,16834112196028232574462890625]
private theorem step4_0:pCrossStep 1 false 24 row3_0=row4_0:=by decide +kernel
def row4_1:Array Nat:=#[1,15,225,3375,50625,759375,11390625,170859375,2562850305,38439367695,576429638625,8640754620975,129444441809985,1937373766910415,28960417429070625,432237372102248175,6439333054613185665,95730878754890843535,1419931727801566358625,21009724848959267436975,310073846584312397553345,4564316509136667262943055,67010596846856451018014625,981237894171960621679563375,14331322315887386777566049025]
private theorem step4_1:pCrossStep 1 false 24 row3_1=row4_1:=by decide +kernel
def row4_2:Array Nat:=#[1,15,225,3375,50601,757815,11329665,169002975,2514339801,37298364615,551599701105,8132020126575,119513112182601,1751058562835415,25579693012648545,372607862275634175,5412901001854979001,78431888799499210215,1133716390940851355985,16350455000577058085775,235305529026711750089001,3379655359068467176929015,48451721991957059701807425,693422857891988994398841375,9908131835562496435813832601]
private theorem step4_2:pCrossStep 1 false 24 row3_2=row4_2:=by decide +kernel
def row4_3:Array Nat:=#[1,15,225,3375,50601,757815,11329665,169002975,2514299481,37294372935,551378949105,8123018888175,119211695103561,1742293304573655,25350758726267745,367116110967390975,5289971683106582841,75833661931211919975,1081388487309054981585,15338978825057401839375,216431236953452288577321,3038031138747863747291895,42430187999495299825826625,589721181503923771978041375,8158277754268993125426047001]
private theorem step4_3:pCrossStep 1 false 24 row3_3=row4_3:=by decide +kernel
def row4_4:Array Nat:=#[1,15,223,3291,48271,704355,10232263,148078491,2135847391,30717594195,440650818103,6306969945291,90089739628111,1284554439916035,18286637265416743,259950298101533691,3690490066435562431,52332277539281053875,741302301469316092183,10490687627522382683691,148331547075688803682351,2095646622834524050991715,29586117248756787106588423,417417480360549874597395291,5885598630461111360730579871]
private theorem step4_4:pCrossStep 1 false 24 row3_4=row4_4:=by decide +kernel
def row4_5:Array Nat:=#[1,15,223,3291,48271,704355,10232263,148078491,2135807071,30713602515,440433694903,6298367874891,89811993211471,1276796921187075,18092276436354343,255475408911562491,3594194025961969471,50371240597781578035,703151854548005586583,9776486937481538277291,135390822470545304609071,1867645378650845737015395,25665009752184997897487623,351387673532110167421395291,4793973649429861136077578271]
private theorem step4_5:pCrossStep 1 false 24 row3_5=row4_5:=by decide +kernel
def row4_6:Array Nat:=#[1,15,223,3291,48247,702795,10172023,146282571,2090209687,29678197515,418800836023,5874893669451,81947500618327,1136969402516235,15695690115432823,215662164423257931,2950333969423718167,40198485227893490955,545658860145683482423,7381260451069078696011,99530207914401690613207,1338147232246433671953675,17942351263357798426584823,239980333379810114470991691,3202432631645094023873527447]
private theorem step4_6:pCrossStep 1 false 24 row3_6=row4_6:=by decide +kernel
def row4_7:Array Nat:=#[1,15,223,3291,48247,702795,10172023,146282571,2090169367,29674205835,418583712823,5866291599051,81670233203287,1129267926974475,15504816418018423,211341580808710731,2859502177064250007,38402456130380600715,511927420901360880823,6774803650364453425611,89026075035783077069527,1161960146385308723916555,15068169365717155359692023,194213828291756252235791691,2488929570213604447024941847]
private theorem step4_7:pCrossStep 1 false 24 row3_7=row4_7:=by decide +kernel
def row4_8:Array Nat:=#[1,14,196,2744,38416,537824,7529536,105413504,1475789056,20661046784,289254654976,4049565169664,56693912375296,793714773254144,11112006825558016,155568095557812224,2177953337809371136,30491346729331195904,426878854210636742656,5976303958948914397184,83668255425284801560576,1171355575953987221848064,16398978063355821105872896,229585692886981495482220544,3214199700417740936751087616]
private theorem step4_8:pCrossStep 1 true 24 row3_0=row4_8:=by decide +kernel
def row4_9:Array Nat:=#[1,14,196,2744,38416,537824,7529536,105413504,1475748736,20657417984,289072005376,4042779313664,56486319734656,788176357170944,10978587254473216,152598688797492224,2115909370326914176,29259965860129512704,403459115473630349056,5546534458462648093184,76017612272290589735296,1038660527408003250539264,14148656981886359351888896,192162707867278581367660544,2602415693607500904436326016]
private theorem step4_9:pCrossStep 1 true 24 row3_1=row4_9:=by decide +kernel
def row4_10:Array Nat:=#[1,14,196,2744,38392,536384,7477576,103951904,1440468232,19891106144,273679480456,3751838034464,51249451307272,697632042670304,9464994089836936,128010435286507424,1726159802816789512,23211785151079904864,311321297376487035016,4165437527071705066784,55608295124568587058952,740828396614616002425824,9850597875892160959522696,130748919024977992890448544,1732620928980367430664579592]
private theorem step4_10:pCrossStep 1 true 24 row3_2=row4_10:=by decide +kernel
def row4_11:Array Nat:=#[1,14,196,2744,38392,536384,7477576,103951904,1440427912,19887477344,273496830856,3745052178464,51042337668232,692143442753504,9334407813216136,125157847436395424,1668023950950537352,22093050490356224864,290803803970745921416,3804165964269486634784,49464524556554467163272,639428443644899408371424,8219847088116083454754696,105107466622409166583888544,1337317148623893147517433992]
private theorem step4_11:pCrossStep 1 true 24 row3_3=row4_11:=by decide +kernel
def row4_12:Array Nat:=#[1,14,194,2666,36386,493754,6667634,89665226,1201479746,16049218394,213799619474,2841312417386,37680069796706,498757007805434,6590834306849714,86964764453595146,1145948959471323266,15082220732022238874,198287480623029542354,2604360581380269294506,34176167557314123755426,448123938237531083942714,5871616316997273792721394,76883073559876995722971466,1006104693545350181409749186]
private theorem step4_12:pCrossStep 1 true 24 row3_4=row4_12:=by decide +kernel
def row4_13:Array Nat:=#[1,14,194,2666,36386,493754,6667634,89665226,1201439426,16045589594,213620598674,2834885812586,37492076304866,493998526077434,6482725499643314,84706013328564746,1101802438826536706,14264950380082597274,183820744678049241554,2357710173905148481706,30102312671910274918946,382636857283401437069114,4843189062272172763153394,61055527998174799057243466,766770662654480949504715586]
private theorem step4_13:pCrossStep 1 true 24 row3_5=row4_13:=by decide +kernel
def row4_14:Array Nat:=#[1,14,194,2666,36362,492314,6616394,88259066,1168608362,15360774554,200493155594,2599383812666,33488091816362,428880809573594,5462487670840394,69220039465561466,873041747186736362,10963925107550481434,137145435817933734794,1709333552672388577466,21234286949409106104362,262989669604074830730074,3248212682673248333742794,40018426910602541832092666,491905178522226610138176362]
private theorem step4_14:pCrossStep 1 true 24 row3_6=row4_14:=by decide +kernel
def row4_15:Array Nat:=#[1,14,194,2666,36362,492314,6616394,88259066,1168568042,15357145754,200314134794,2592957207866,33300577326122,424172144011994,5357124979806794,67068953530163066,832278528845130602,10237515109117963034,124847882307098560394,1509946410041198900666,18117861325854951501482,215781616244585450710874,2552088843193527711803594,29989439692705766472476666,350306606359598527541558762]
private theorem step4_15:pCrossStep 1 true 24 row3_7=row4_15:=by decide +kernel
theorem m0:pCrossL4DP 0 24=row4_0:=by
  change pCrossStep 1 false 24 (pCrossStep 2 false 24 (pCrossStep 4 false 24 (pCrossStep 8 false 24 (tab 25 (fun z=>if z=0 then 1 else 0)))))=_
  rw [first,step1_0,step2_0,step3_0,step4_0]
theorem m1:pCrossL4DP 1 24=row4_1:=by
  change pCrossStep 1 false 24 (pCrossStep 2 false 24 (pCrossStep 4 false 24 (pCrossStep 8 true 24 (tab 25 (fun z=>if z=0 then 1 else 0)))))=_
  rw [first,step1_1,step2_1,step3_1,step4_1]
theorem m2:pCrossL4DP 2 24=row4_2:=by
  change pCrossStep 1 false 24 (pCrossStep 2 false 24 (pCrossStep 4 true 24 (pCrossStep 8 false 24 (tab 25 (fun z=>if z=0 then 1 else 0)))))=_
  rw [first,step1_0,step2_2,step3_2,step4_2]
theorem m3:pCrossL4DP 3 24=row4_3:=by
  change pCrossStep 1 false 24 (pCrossStep 2 false 24 (pCrossStep 4 true 24 (pCrossStep 8 true 24 (tab 25 (fun z=>if z=0 then 1 else 0)))))=_
  rw [first,step1_1,step2_3,step3_3,step4_3]
theorem m4:pCrossL4DP 4 24=row4_4:=by
  change pCrossStep 1 false 24 (pCrossStep 2 true 24 (pCrossStep 4 false 24 (pCrossStep 8 false 24 (tab 25 (fun z=>if z=0 then 1 else 0)))))=_
  rw [first,step1_0,step2_0,step3_4,step4_4]
theorem m5:pCrossL4DP 5 24=row4_5:=by
  change pCrossStep 1 false 24 (pCrossStep 2 true 24 (pCrossStep 4 false 24 (pCrossStep 8 true 24 (tab 25 (fun z=>if z=0 then 1 else 0)))))=_
  rw [first,step1_1,step2_1,step3_5,step4_5]
theorem m6:pCrossL4DP 6 24=row4_6:=by
  change pCrossStep 1 false 24 (pCrossStep 2 true 24 (pCrossStep 4 true 24 (pCrossStep 8 false 24 (tab 25 (fun z=>if z=0 then 1 else 0)))))=_
  rw [first,step1_0,step2_2,step3_6,step4_6]
theorem m7:pCrossL4DP 7 24=row4_7:=by
  change pCrossStep 1 false 24 (pCrossStep 2 true 24 (pCrossStep 4 true 24 (pCrossStep 8 true 24 (tab 25 (fun z=>if z=0 then 1 else 0)))))=_
  rw [first,step1_1,step2_3,step3_7,step4_7]
theorem m8:pCrossL4DP 8 24=row4_8:=by
  change pCrossStep 1 true 24 (pCrossStep 2 false 24 (pCrossStep 4 false 24 (pCrossStep 8 false 24 (tab 25 (fun z=>if z=0 then 1 else 0)))))=_
  rw [first,step1_0,step2_0,step3_0,step4_8]
theorem m9:pCrossL4DP 9 24=row4_9:=by
  change pCrossStep 1 true 24 (pCrossStep 2 false 24 (pCrossStep 4 false 24 (pCrossStep 8 true 24 (tab 25 (fun z=>if z=0 then 1 else 0)))))=_
  rw [first,step1_1,step2_1,step3_1,step4_9]
theorem m10:pCrossL4DP 10 24=row4_10:=by
  change pCrossStep 1 true 24 (pCrossStep 2 false 24 (pCrossStep 4 true 24 (pCrossStep 8 false 24 (tab 25 (fun z=>if z=0 then 1 else 0)))))=_
  rw [first,step1_0,step2_2,step3_2,step4_10]
theorem m11:pCrossL4DP 11 24=row4_11:=by
  change pCrossStep 1 true 24 (pCrossStep 2 false 24 (pCrossStep 4 true 24 (pCrossStep 8 true 24 (tab 25 (fun z=>if z=0 then 1 else 0)))))=_
  rw [first,step1_1,step2_3,step3_3,step4_11]
theorem m12:pCrossL4DP 12 24=row4_12:=by
  change pCrossStep 1 true 24 (pCrossStep 2 true 24 (pCrossStep 4 false 24 (pCrossStep 8 false 24 (tab 25 (fun z=>if z=0 then 1 else 0)))))=_
  rw [first,step1_0,step2_0,step3_4,step4_12]
theorem m13:pCrossL4DP 13 24=row4_13:=by
  change pCrossStep 1 true 24 (pCrossStep 2 true 24 (pCrossStep 4 false 24 (pCrossStep 8 true 24 (tab 25 (fun z=>if z=0 then 1 else 0)))))=_
  rw [first,step1_1,step2_1,step3_5,step4_13]
theorem m14:pCrossL4DP 14 24=row4_14:=by
  change pCrossStep 1 true 24 (pCrossStep 2 true 24 (pCrossStep 4 true 24 (pCrossStep 8 false 24 (tab 25 (fun z=>if z=0 then 1 else 0)))))=_
  rw [first,step1_0,step2_2,step3_6,step4_14]
theorem m15:pCrossL4DP 15 24=row4_15:=by
  change pCrossStep 1 true 24 (pCrossStep 2 true 24 (pCrossStep 4 true 24 (pCrossStep 8 true 24 (tab 25 (fun z=>if z=0 then 1 else 0)))))=_
  rw [first,step1_1,step2_3,step3_7,step4_15]
#print axioms m15
end
end F5Caps2833.Occupancy.Grid.Table.Cross
end

section
namespace F5Caps2833.Occupancy.Grid.Table
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section
open Classical
def sgn:Nat→ℤ
| 0=>1
| 1=>-1
| 2=>-1
| 3=>1
| 4=>-1
| 5=>1
| 6=>1
| 7=>-1
| 8=>-1
| 9=>1
| 10=>1
| 11=>-1
| 12=>1
| 13=>-1
| 14=>-1
| 15=>1
| 16=>-1
| 17=>1
| 18=>1
| 19=>-1
| 20=>1
| 21=>-1
| 22=>-1
| 23=>1
| 24=>1
| 25=>-1
| 26=>-1
| 27=>1
| 28=>-1
| 29=>1
| 30=>1
| 31=>-1
| _=>0
private def a0:Nat→Nat
| 0=>1
| 1=>15
| 2=>225
| 3=>3375
| 4=>50625
| 5=>759375
| 6=>11390625
| 7=>170859375
| 8=>2562890625
| 9=>38443359375
| 10=>576650390625
| 11=>8649755859375
| 12=>129746337890625
| 13=>1946195068359375
| 14=>29192926025390625
| 15=>437893890380859375
| 16=>6568408355712890625
| 17=>98526125335693359375
| 18=>1477891880035400390625
| 19=>22168378200531005859375
| 20=>332525673007965087890625
| 21=>4987885095119476318359375
| 22=>74818276426792144775390625
| 23=>1122274146401882171630859375
| 24=>16834112196028232574462890625
| _=>0
private def a1:Nat→Nat
| 0=>1
| 1=>15
| 2=>225
| 3=>3375
| 4=>50625
| 5=>759375
| 6=>11390625
| 7=>170859375
| 8=>2562850305
| 9=>38439367695
| 10=>576429638625
| 11=>8640754620975
| 12=>129444441809985
| 13=>1937373766910415
| 14=>28960417429070625
| 15=>432237372102248175
| 16=>6439333054613185665
| 17=>95730878754890843535
| 18=>1419931727801566358625
| 19=>21009724848959267436975
| 20=>310073846584312397553345
| 21=>4564316509136667262943055
| 22=>67010596846856451018014625
| 23=>981237894171960621679563375
| 24=>14331322315887386777566049025
| _=>0
private def a2:Nat→Nat
| 0=>1
| 1=>15
| 2=>225
| 3=>3375
| 4=>50601
| 5=>757815
| 6=>11329665
| 7=>169002975
| 8=>2514339801
| 9=>37298364615
| 10=>551599701105
| 11=>8132020126575
| 12=>119513112182601
| 13=>1751058562835415
| 14=>25579693012648545
| 15=>372607862275634175
| 16=>5412901001854979001
| 17=>78431888799499210215
| 18=>1133716390940851355985
| 19=>16350455000577058085775
| 20=>235305529026711750089001
| 21=>3379655359068467176929015
| 22=>48451721991957059701807425
| 23=>693422857891988994398841375
| 24=>9908131835562496435813832601
| _=>0
private def a3:Nat→Nat
| 0=>1
| 1=>15
| 2=>225
| 3=>3375
| 4=>50601
| 5=>757815
| 6=>11329665
| 7=>169002975
| 8=>2514299481
| 9=>37294372935
| 10=>551378949105
| 11=>8123018888175
| 12=>119211695103561
| 13=>1742293304573655
| 14=>25350758726267745
| 15=>367116110967390975
| 16=>5289971683106582841
| 17=>75833661931211919975
| 18=>1081388487309054981585
| 19=>15338978825057401839375
| 20=>216431236953452288577321
| 21=>3038031138747863747291895
| 22=>42430187999495299825826625
| 23=>589721181503923771978041375
| 24=>8158277754268993125426047001
| _=>0
private def a4:Nat→Nat
| 0=>1
| 1=>15
| 2=>223
| 3=>3291
| 4=>48271
| 5=>704355
| 6=>10232263
| 7=>148078491
| 8=>2135847391
| 9=>30717594195
| 10=>440650818103
| 11=>6306969945291
| 12=>90089739628111
| 13=>1284554439916035
| 14=>18286637265416743
| 15=>259950298101533691
| 16=>3690490066435562431
| 17=>52332277539281053875
| 18=>741302301469316092183
| 19=>10490687627522382683691
| 20=>148331547075688803682351
| 21=>2095646622834524050991715
| 22=>29586117248756787106588423
| 23=>417417480360549874597395291
| 24=>5885598630461111360730579871
| _=>0
private def a5:Nat→Nat
| 0=>1
| 1=>15
| 2=>223
| 3=>3291
| 4=>48271
| 5=>704355
| 6=>10232263
| 7=>148078491
| 8=>2135807071
| 9=>30713602515
| 10=>440433694903
| 11=>6298367874891
| 12=>89811993211471
| 13=>1276796921187075
| 14=>18092276436354343
| 15=>255475408911562491
| 16=>3594194025961969471
| 17=>50371240597781578035
| 18=>703151854548005586583
| 19=>9776486937481538277291
| 20=>135390822470545304609071
| 21=>1867645378650845737015395
| 22=>25665009752184997897487623
| 23=>351387673532110167421395291
| 24=>4793973649429861136077578271
| _=>0
private def a6:Nat→Nat
| 0=>1
| 1=>15
| 2=>223
| 3=>3291
| 4=>48247
| 5=>702795
| 6=>10172023
| 7=>146282571
| 8=>2090209687
| 9=>29678197515
| 10=>418800836023
| 11=>5874893669451
| 12=>81947500618327
| 13=>1136969402516235
| 14=>15695690115432823
| 15=>215662164423257931
| 16=>2950333969423718167
| 17=>40198485227893490955
| 18=>545658860145683482423
| 19=>7381260451069078696011
| 20=>99530207914401690613207
| 21=>1338147232246433671953675
| 22=>17942351263357798426584823
| 23=>239980333379810114470991691
| 24=>3202432631645094023873527447
| _=>0
private def a7:Nat→Nat
| 0=>1
| 1=>15
| 2=>223
| 3=>3291
| 4=>48247
| 5=>702795
| 6=>10172023
| 7=>146282571
| 8=>2090169367
| 9=>29674205835
| 10=>418583712823
| 11=>5866291599051
| 12=>81670233203287
| 13=>1129267926974475
| 14=>15504816418018423
| 15=>211341580808710731
| 16=>2859502177064250007
| 17=>38402456130380600715
| 18=>511927420901360880823
| 19=>6774803650364453425611
| 20=>89026075035783077069527
| 21=>1161960146385308723916555
| 22=>15068169365717155359692023
| 23=>194213828291756252235791691
| 24=>2488929570213604447024941847
| _=>0
private def a8:Nat→Nat
| 0=>1
| 1=>14
| 2=>196
| 3=>2744
| 4=>38416
| 5=>537824
| 6=>7529536
| 7=>105413504
| 8=>1475789056
| 9=>20661046784
| 10=>289254654976
| 11=>4049565169664
| 12=>56693912375296
| 13=>793714773254144
| 14=>11112006825558016
| 15=>155568095557812224
| 16=>2177953337809371136
| 17=>30491346729331195904
| 18=>426878854210636742656
| 19=>5976303958948914397184
| 20=>83668255425284801560576
| 21=>1171355575953987221848064
| 22=>16398978063355821105872896
| 23=>229585692886981495482220544
| 24=>3214199700417740936751087616
| _=>0
private def a9:Nat→Nat
| 0=>1
| 1=>14
| 2=>196
| 3=>2744
| 4=>38416
| 5=>537824
| 6=>7529536
| 7=>105413504
| 8=>1475748736
| 9=>20657417984
| 10=>289072005376
| 11=>4042779313664
| 12=>56486319734656
| 13=>788176357170944
| 14=>10978587254473216
| 15=>152598688797492224
| 16=>2115909370326914176
| 17=>29259965860129512704
| 18=>403459115473630349056
| 19=>5546534458462648093184
| 20=>76017612272290589735296
| 21=>1038660527408003250539264
| 22=>14148656981886359351888896
| 23=>192162707867278581367660544
| 24=>2602415693607500904436326016
| _=>0
private def a10:Nat→Nat
| 0=>1
| 1=>14
| 2=>196
| 3=>2744
| 4=>38392
| 5=>536384
| 6=>7477576
| 7=>103951904
| 8=>1440468232
| 9=>19891106144
| 10=>273679480456
| 11=>3751838034464
| 12=>51249451307272
| 13=>697632042670304
| 14=>9464994089836936
| 15=>128010435286507424
| 16=>1726159802816789512
| 17=>23211785151079904864
| 18=>311321297376487035016
| 19=>4165437527071705066784
| 20=>55608295124568587058952
| 21=>740828396614616002425824
| 22=>9850597875892160959522696
| 23=>130748919024977992890448544
| 24=>1732620928980367430664579592
| _=>0
private def a11:Nat→Nat
| 0=>1
| 1=>14
| 2=>196
| 3=>2744
| 4=>38392
| 5=>536384
| 6=>7477576
| 7=>103951904
| 8=>1440427912
| 9=>19887477344
| 10=>273496830856
| 11=>3745052178464
| 12=>51042337668232
| 13=>692143442753504
| 14=>9334407813216136
| 15=>125157847436395424
| 16=>1668023950950537352
| 17=>22093050490356224864
| 18=>290803803970745921416
| 19=>3804165964269486634784
| 20=>49464524556554467163272
| 21=>639428443644899408371424
| 22=>8219847088116083454754696
| 23=>105107466622409166583888544
| 24=>1337317148623893147517433992
| _=>0
private def a12:Nat→Nat
| 0=>1
| 1=>14
| 2=>194
| 3=>2666
| 4=>36386
| 5=>493754
| 6=>6667634
| 7=>89665226
| 8=>1201479746
| 9=>16049218394
| 10=>213799619474
| 11=>2841312417386
| 12=>37680069796706
| 13=>498757007805434
| 14=>6590834306849714
| 15=>86964764453595146
| 16=>1145948959471323266
| 17=>15082220732022238874
| 18=>198287480623029542354
| 19=>2604360581380269294506
| 20=>34176167557314123755426
| 21=>448123938237531083942714
| 22=>5871616316997273792721394
| 23=>76883073559876995722971466
| 24=>1006104693545350181409749186
| _=>0
private def a13:Nat→Nat
| 0=>1
| 1=>14
| 2=>194
| 3=>2666
| 4=>36386
| 5=>493754
| 6=>6667634
| 7=>89665226
| 8=>1201439426
| 9=>16045589594
| 10=>213620598674
| 11=>2834885812586
| 12=>37492076304866
| 13=>493998526077434
| 14=>6482725499643314
| 15=>84706013328564746
| 16=>1101802438826536706
| 17=>14264950380082597274
| 18=>183820744678049241554
| 19=>2357710173905148481706
| 20=>30102312671910274918946
| 21=>382636857283401437069114
| 22=>4843189062272172763153394
| 23=>61055527998174799057243466
| 24=>766770662654480949504715586
| _=>0
private def a14:Nat→Nat
| 0=>1
| 1=>14
| 2=>194
| 3=>2666
| 4=>36362
| 5=>492314
| 6=>6616394
| 7=>88259066
| 8=>1168608362
| 9=>15360774554
| 10=>200493155594
| 11=>2599383812666
| 12=>33488091816362
| 13=>428880809573594
| 14=>5462487670840394
| 15=>69220039465561466
| 16=>873041747186736362
| 17=>10963925107550481434
| 18=>137145435817933734794
| 19=>1709333552672388577466
| 20=>21234286949409106104362
| 21=>262989669604074830730074
| 22=>3248212682673248333742794
| 23=>40018426910602541832092666
| 24=>491905178522226610138176362
| _=>0
private def a15:Nat→Nat
| 0=>1
| 1=>14
| 2=>194
| 3=>2666
| 4=>36362
| 5=>492314
| 6=>6616394
| 7=>88259066
| 8=>1168568042
| 9=>15357145754
| 10=>200314134794
| 11=>2592957207866
| 12=>33300577326122
| 13=>424172144011994
| 14=>5357124979806794
| 15=>67068953530163066
| 16=>832278528845130602
| 17=>10237515109117963034
| 18=>124847882307098560394
| 19=>1509946410041198900666
| 20=>18117861325854951501482
| 21=>215781616244585450710874
| 22=>2552088843193527711803594
| 23=>29989439692705766472476666
| 24=>350306606359598527541558762
| _=>0
def crossing:Nat→Nat→Nat
| 0=>a0
| 1=>a1
| 2=>a2
| 3=>a3
| 4=>a4
| 5=>a5
| 6=>a6
| 7=>a7
| 8=>a8
| 9=>a9
| 10=>a10
| 11=>a11
| 12=>a12
| 13=>a13
| 14=>a14
| 15=>a15
| _=>fun _=>0
private theorem cr0 (u:Fin 25):crossing 0 u.val=(pCrossL4DP 0 24).getD u.val 0:=by rw [Cross.m0];revert u;decide +kernel
private theorem cr1 (u:Fin 25):crossing 1 u.val=(pCrossL4DP 1 24).getD u.val 0:=by rw [Cross.m1];revert u;decide +kernel
private theorem cr2 (u:Fin 25):crossing 2 u.val=(pCrossL4DP 2 24).getD u.val 0:=by rw [Cross.m2];revert u;decide +kernel
private theorem cr3 (u:Fin 25):crossing 3 u.val=(pCrossL4DP 3 24).getD u.val 0:=by rw [Cross.m3];revert u;decide +kernel
private theorem cr4 (u:Fin 25):crossing 4 u.val=(pCrossL4DP 4 24).getD u.val 0:=by rw [Cross.m4];revert u;decide +kernel
private theorem cr5 (u:Fin 25):crossing 5 u.val=(pCrossL4DP 5 24).getD u.val 0:=by rw [Cross.m5];revert u;decide +kernel
private theorem cr6 (u:Fin 25):crossing 6 u.val=(pCrossL4DP 6 24).getD u.val 0:=by rw [Cross.m6];revert u;decide +kernel
private theorem cr7 (u:Fin 25):crossing 7 u.val=(pCrossL4DP 7 24).getD u.val 0:=by rw [Cross.m7];revert u;decide +kernel
private theorem cr8 (u:Fin 25):crossing 8 u.val=(pCrossL4DP 8 24).getD u.val 0:=by rw [Cross.m8];revert u;decide +kernel
private theorem cr9 (u:Fin 25):crossing 9 u.val=(pCrossL4DP 9 24).getD u.val 0:=by rw [Cross.m9];revert u;decide +kernel
private theorem cr10 (u:Fin 25):crossing 10 u.val=(pCrossL4DP 10 24).getD u.val 0:=by rw [Cross.m10];revert u;decide +kernel
private theorem cr11 (u:Fin 25):crossing 11 u.val=(pCrossL4DP 11 24).getD u.val 0:=by rw [Cross.m11];revert u;decide +kernel
private theorem cr12 (u:Fin 25):crossing 12 u.val=(pCrossL4DP 12 24).getD u.val 0:=by rw [Cross.m12];revert u;decide +kernel
private theorem cr13 (u:Fin 25):crossing 13 u.val=(pCrossL4DP 13 24).getD u.val 0:=by rw [Cross.m13];revert u;decide +kernel
private theorem cr14 (u:Fin 25):crossing 14 u.val=(pCrossL4DP 14 24).getD u.val 0:=by rw [Cross.m14];revert u;decide +kernel
private theorem cr15 (u:Fin 25):crossing 15 u.val=(pCrossL4DP 15 24).getD u.val 0:=by rw [Cross.m15];revert u;decide +kernel
theorem cross_ok (m:Fin 16) (u:Fin 25):crossing m.val u.val=(pCrossL4DP m.val 24).getD u.val 0:=by
   fin_cases m <;> first | exact cr0 u | exact cr1 u | exact cr2 u | exact cr3 u | exact cr4 u | exact cr5 u | exact cr6 u | exact cr7 u | exact cr8 u | exact cr9 u | exact cr10 u | exact cr11 u | exact cr12 u | exact cr13 u | exact cr14 u | exact cr15 u
private theorem round4 (k:Fin 16): maskOfFinset4 (selected k.val:Finset (Fin 4))=k.val:=by revert k;decide +kernel
private theorem bound4 (s:Finset (Fin 4)):maskOfFinset4 s<16:=by revert s;decide +kernel
private def repr4:Fin 16 ≃ Finset (Fin 4) where
   toFun k:=selected k.val
   invFun s:=⟨maskOfFinset4 s,bound4 s⟩
   left_inv k:=Fin.ext (round4 k)
   right_inv:=select4
private theorem sign4 (k:Fin 16):(-1:ℤ)^(selected k.val:Finset (Fin 4)).card=sgn k.val:=by revert k;decide +kernel
theorem enum4 (f:Nat→ℤ) : (∑s∈(Finset.univ:Finset (Fin 4)).powerset,(-1:ℤ)^s.card*f (maskOfFinset4 s))=∑k:Fin 16,sgn k.val * f k.val :=by
   rw [Finset.powerset_univ,←Equiv.sum_comp repr4 (fun s=>(-1:ℤ)^s.card*f (maskOfFinset4 s))]
   apply Finset.sum_congr rfl;intro k _;change (-1:ℤ)^((selected k.val:Finset (Fin 4)).card)*f (maskOfFinset4 (selected k.val:Finset (Fin 4)))=_
   rw [round4,sign4]
private theorem round5 (k:Fin 32): mask5 (selected k.val:Finset (Fin 5))=k.val:=by revert k;decide +kernel
private theorem bound5 (s:Finset (Fin 5)):mask5 s<32:=by revert s;decide +kernel
private def repr5:Fin 32 ≃ Finset (Fin 5) where
   toFun k:=selected k.val
   invFun s:=⟨mask5 s,bound5 s⟩
   left_inv k:=Fin.ext (round5 k)
   right_inv:=select5
private theorem sign5 (k:Fin 32):(-1:ℤ)^(selected k.val:Finset (Fin 5)).card=sgn k.val:=by revert k;decide +kernel
theorem enum5 (f:Nat→ℤ) : (∑s∈(Finset.univ:Finset (Fin 5)).powerset,(-1:ℤ)^s.card*f (mask5 s))=∑k:Fin 32,sgn k.val * f k.val :=by
   rw [Finset.powerset_univ,←Equiv.sum_comp repr5 (fun s=>(-1:ℤ)^s.card*f (mask5 s))]
   apply Finset.sum_congr rfl;intro k _;change (-1:ℤ)^((selected k.val:Finset (Fin 5)).card)*f (mask5 (selected k.val:Finset (Fin 5)))=_
   rw [round5,sign5]
#print axioms cross_ok
#print axioms enum4
#print axioms enum5
end
end F5Caps2833.Occupancy.Grid.Table
end
