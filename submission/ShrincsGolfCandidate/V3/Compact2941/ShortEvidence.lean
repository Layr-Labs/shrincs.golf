import ShrincsGolfCandidate.V3.Compact2941.ShortModel

namespace ShrincsGolfCandidate.V3.Compact2941.ShortModel
open ShrincsGolf Spec Wire
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000

structure PayloadEq (x y : Sig) : Prop where
  rand : x.rand=y.rand
  authTop : x.uPath=y.uPath
  forest : x.bgs6=y.bgs6
  finalRound : x.bgs7=y.bgs7
  wots : ∀ l, (x.ht l).wots=(y.ht l).wots
  auth : ∀ l, (x.ht l).auth=(y.ht l).auth

theorem PayloadEq.node {x y : Sig} (e : PayloadEq x y) (i : Fin 182) :
    sigNode x i = sigNode y i := by
  simp only [sigNode,e.rand,e.authTop,e.forest,e.finalRound,e.wots,e.auth]

theorem PayloadEq.low {x y : Sig} (e : PayloadEq x y) :
    (longView (encodeSig x)).lowNodes = (longView (encodeSig y)).lowNodes := by
  change (encodeSig x).extractLsb' 0 23296 = (encodeSig y).extractLsb' 0 23296
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  let j : Fin 368 := ⟨i/64,by omega⟩
  have sm : j.val<364 := by dsimp [j];omega
  have eq : sigWord x j=sigWord y j := by simp only [sigWord,dif_pos sm,e.node]
  have xw := Requests.unpackWord_packWords (sigWord x) j
  have yw := Requests.unpackWord_packWords (sigWord y) j
  change (encodeSig x).extractLsb' (64*j.val) 64=_ at xw
  change (encodeSig y).extractLsb' (64*j.val) 64=_ at yw
  have byBit := congrArg (fun v => BitVec.getLsbD v (i%64)) (xw.trans (eq.trans yw.symm))
  have pos : 64*j.val+i%64=i := by dsimp [j];omega
  simpa (disch:=omega) only [BitVec.getLsbD_extractLsb',hi,Nat.mod_lt _ (by decide : 0<64),
    decide_true,Bool.true_and,Nat.zero_add,pos] using byBit

theorem PayloadEq.topW {x y : Sig} (e : PayloadEq x y) (l : Fin 4) : sigWotsTop x l = sigWotsTop y l := by
  simp only [sigWotsTop,e.wots]
theorem PayloadEq.topF {x y : Sig} (e : PayloadEq x y) : sigFtsTop x = sigFtsTop y := by
  simp only [sigFtsTop,e.forest,e.finalRound]

theorem equal_quota {x y : Sig} (e : PayloadEq x y)
    (f : x.ctrFts.toNat/kFts = y.ctrFts.toNat/kFts)
    (g : ∀ l : Fin 4, (x.ht l).ctr.toNat/kHt l=(y.ht l).ctr.toNat/kHt l) :
    pack (encodeSig x) = pack (encodeSig y) := by
  have ff : (longView (encodeSig x)).f.toNat/16=(longView (encodeSig y)).f.toNat/16 := by
    simpa only [Views.fts,decodeSig_encodeSig,kFts] using f
  have gs : (longView (encodeSig x)).grouped = (longView (encodeSig y)).grouped := by
    simp only [Parts.grouped,Views.c0,Views.c1,Views.c2,Views.c3,decodeSig_encodeSig,Counters.Raw.mk.injEq]
    exact ⟨g 0,g 1,g 2,g 3⟩
  simp only [pack,fits_iff_grouped,gs]
  split
  · apply congrArg (fun z => some (compactView.symm z))
    unfold packed
    rw [gs,ff,e.low,Views.top02,Views.top02,Views.top13,Views.top13,Views.topBgs,Views.topBgs]
    simp only [e.topW,e.topF]
  · rfl

theorem basePack (w : Short) (ok : usable (compactView w)) :
    pack (encodeSig (signature w)) = some w := by
  rw [signature,encodeSig_decodeSig]
  apply pack_restore w zeroOffsets
  simp only [restore,if_pos ok,longBytes]

theorem recoveredPack (h : Hash) (m : Message) (w : Short) (ok : usable (compactView w)) :
    pack (encodeSig (recoveredSig h m (signature w))) = some w := by
  obtain ⟨f,l⟩ := aligned w ok
  obtain ⟨r,u,b,c,g,lg⟩ := recovered_fields h m (signature w) (headroom w ok) f l
  exact (equal_quota ⟨r,u,b,c,fun i => (lg i).1,fun i => (lg i).2.1⟩ g (fun i => (lg i).2.2)).trans (basePack w ok)

theorem basePayload (s : Sig) : PayloadEq (baseSig s) s :=
  ⟨rfl,rfl,rfl,rfl,fun _ => rfl,fun _ => rfl⟩

private theorem partsBase (s : Sig) (p : Parts) (hp : p=longView (encodeSig s)) (ok : fits p) :
    longView (encodeSig (baseSig s))=rebuild (packed p) zeroOffsets := by
  subst p
  let q := longView (encodeSig s)
  have fsmall : q.f.toNat/16<2^21 := ok.1
  have rf := Counters.decode_encode q.grouped ok.2.1
  have f0 : q.f=s.ctrFts := by rw [show q=longView (encodeSig s) by rfl,Views.fts,decodeSig_encodeSig]
  have c0 : q.c0=(s.ht 0).ctr := by rw [show q=longView (encodeSig s) by rfl,Views.c0,decodeSig_encodeSig]
  have c1 : q.c1=(s.ht 1).ctr := by rw [show q=longView (encodeSig s) by rfl,Views.c1,decodeSig_encodeSig]
  have c2 : q.c2=(s.ht 2).ctr := by rw [show q=longView (encodeSig s) by rfl,Views.c2,decodeSig_encodeSig]
  have c3 : q.c3=(s.ht 3).ctr := by rw [show q=longView (encodeSig s) by rfl,Views.c3,decodeSig_encodeSig]
  have eq (x y : Parts) (a : x.lowNodes=y.lowNodes) (b : x.w02=y.w02) (c : x.w13=y.w13)
      (d : x.bgs=y.bgs) (e : x.f=y.f) (z : x.c0=y.c0) (g : x.c1=y.c1) (i : x.c2=y.c2)
      (j : x.c3=y.c3) : x=y := by cases x;cases y;congr
  apply eq
  · exact (basePayload s).low
  · change (longView (encodeSig (baseSig s))).w02=(longView (encodeSig s)).w02
    simp only [Views.top02,(basePayload s).topW]
  · change (longView (encodeSig (baseSig s))).w13=(longView (encodeSig s)).w13
    simp only [Views.top13,(basePayload s).topW]
  · change (longView (encodeSig (baseSig s))).bgs=(longView (encodeSig s)).bgs
    simp only [Views.topBgs,(basePayload s).topF]
  · rw [Views.fts,decodeSig_encodeSig]
    change BitVec.ofNat 25 (16*(s.ctrFts.toNat/16))=BitVec.ofNat 25 (16*(BitVec.ofNat 21 (q.f.toNat/16)).toNat+0)
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fsmall,Nat.add_zero,f0]
  · rw [Views.c0,decodeSig_encodeSig]
    change BitVec.ofNat 23 (16*((s.ht 0).ctr.toNat/16))=BitVec.ofNat 23 (16*(Counters.decode (Counters.encode q.grouped)).c0+0)
    rw [rf,Nat.add_zero];change _=BitVec.ofNat 23 (16*(q.c0.toNat/16));rw [c0] <;> rfl
  · rw [Views.c1,decodeSig_encodeSig]
    change BitVec.ofNat 23 (16*((s.ht 1).ctr.toNat/16))=BitVec.ofNat 23 (16*(Counters.decode (Counters.encode q.grouped)).c1+0)
    rw [rf,Nat.add_zero];change _=BitVec.ofNat 23 (16*(q.c1.toNat/16));rw [c1] <;> rfl
  · rw [Views.c2,decodeSig_encodeSig]
    change BitVec.ofNat 23 (16*((s.ht 2).ctr.toNat/16))=BitVec.ofNat 23 (16*(Counters.decode (Counters.encode q.grouped)).c2+0)
    rw [rf,Nat.add_zero];change _=BitVec.ofNat 23 (16*(q.c2.toNat/16));rw [c2] <;> rfl
  · rw [Views.c3,decodeSig_encodeSig]
    change BitVec.ofNat 22 (8*((s.ht 3).ctr.toNat/8))=BitVec.ofNat 22 (8*(Counters.decode (Counters.encode q.grouped)).c3+0)
    rw [rf,Nat.add_zero];change _=BitVec.ofNat 22 (8*(q.c3.toNat/8));rw [c3] <;> rfl

theorem pack_base (s : Sig) (w : Short) (packedSig : pack (encodeSig s)=some w) :
    usable (compactView w) ∧ signature w=baseSig s := by
  let p:=longView (encodeSig s)
  change (if fits p then some (compactView.symm (packed p)) else none)=some w at packedSig
  by_cases ok : fits p
  · have enc : compactView.symm (packed p)=w := Option.some.inj (by simpa only [if_pos ok] using packedSig)
    subst w
    have same := partsBase s p rfl ok
    constructor
    · simp only [Equiv.apply_symm_apply]
      change Counters.valid (Counters.encode p.grouped) ∧ inRange (Counters.decode (Counters.encode p.grouped))
      rw [Counters.decode_encode _ ok.2.1]
      exact ⟨Counters.valid_encode _ ok.2.1,ok.2.2⟩
    · rw [signature,longBytes,Equiv.apply_symm_apply,← same,Equiv.symm_apply_apply,decodeSig_encodeSig]
  · simp only [if_neg ok] at packedSig
    cases packedSig
end ShrincsGolfCandidate.V3.Compact2941.ShortModel
