-- Modified 2026-12-22 (Yukon, MG: one `sgS` for the walk's packet+hash and F2's; ours): `sgWalk` words 66..92 are `sgCallP`/`sgPrepW`/`sgCallH`/`sgFreshW`; `sg_hash`/`sg_pkt`, `WalkK.hash`/`pkt`/`fex`; walk budgets +3/+4 (tips 68, ask 80/86).
-- Modified 2026-12-21 (Yukon, P5a / S-MOD-SELECT + S-TWINS-16W: shared 20w/13w modular slot indexer and 16w twins unpack; ownerCode tail relocated into freed holes; ours)
-- Yukon, C18: the signer's fallback calls the lazy walk's pieces (idea: RKursatV, submission 979dcf0d, change 18)
import ShrincsGolfCandidate.Match.Machine.KeygenTopOk

/-! Yukon C18: the signer's shared walk at 0x31dc in K18's form (KL1 L2's keygen proofs, moved to the signer).
* word 64 (0x32dc) is the `lhu` pop (`popMarkedCode`);
* word 105 (0x3380) `jal x0,0x26d4` jumps to the stub at 0x26d4 (`or x7,x24,x7; sd x7,16(x6); jalr x0,0(x1)`),
  so a walk put returns to word 107 (0x3388) while x1 = 0x3388: the walk is a `WalkW` with `xp = 2`;
* word 106 (0x3384) `jal x1,0x31b0` is the searches' entry: x1 = 0x3388, then the top search's bucket clear;
* `sgTr` at 0x26e0 (x1 = 0x3388, `j 0x3350`) is the grid hash end's and the return block's way into the put;
* `sgTr2` at 0x26ec (x1 = 0x3388, `j 0x31dc`) is the lower search's re-entry: 0x20f4 jumps to it. -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.C18
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open Packed Sr.TopE
open ShrincsGolfCandidate.S2795.Scheme (hQuery)

set_option maxRecDepth 8000

variable {im : Image} {s : MachineState}


namespace Pair
set_option maxHeartbeats 600000

def low : List (BitVec 32) := [0x46800fef#32, 0x05c0006f#32, 0x0183ec03#32, 0x00030c93#32, 0x4700006f#32, 0x46c00fef#32, 0x4a80006f#32, 0x0002b683#32,
  0x0206d713#32, 0x02069693#32, 0x0206d693#32, 0x02039813#32, 0x00680833#32, 0x0102b423#32, 0x40e00833#32, 0x02e87833#32,
  0x0302b023#32, 0x0302b783#32, 0x00f037b3#32, 0x03000813#32, 0x00f85833#32, 0x00263793#32, 0xfff78793#32, 0x5410006f#32]
def high : List (BitVec 32) := [0x00800fef#32, 0x05c0006f#32, 0x00741393#32, 0x012383b3#32, 0x01c4ee03#32, 0xb80e1ae3#32, 0x00030c13#32, 0x0583ec83#32,
  0x0083ee83#32, 0x0483ef03#32, 0x001c1693#32, 0x018686b3#32, 0x00369693#32, 0x00de86b3#32, 0xfe868693#32, 0x001c9713#32,
  0x01970733#32, 0x00371713#32, 0x00ef0733#32, 0xfe870713#32, 0x00068e93#32, 0x000e0463#32, 0x00070e93#32, 0x000f8067#32]

structure Linked (im : Image) : Prop where
  lo : CodeAt im 0x2e1c low
  hi : CodeAt im 0x327c high

def selectWords : List (BitVec 32) := [0x00741393#32, 0x012383b3#32, 0x01c4ee03#32, 0xb80e1ae3#32]
shrincs_block selectB := symRun {} selectWords 0x3284#64 4
def leftWords : List (BitVec 32) := [0x0183ec03#32, 0x00030c93#32, 0x4700006f#32]
shrincs_block leftB := symRun {} leftWords 0x2e24#64 3
def rightWords : List (BitVec 32) := [0x00030c13#32, 0x0583ec83#32]
shrincs_block rightB := symRun {} rightWords 0x3294#64 2
def ptrWords : List (BitVec 32) := [0x0083ee83#32, 0x0483ef03#32, 0x001c1693#32, 0x018686b3#32, 0x00369693#32, 0x00de86b3#32, 0xfe868693#32, 0x001c9713#32,
  0x01970733#32, 0x00371713#32, 0x00ef0733#32, 0xfe870713#32, 0x00068e93#32, 0x000e0463#32]
shrincs_block ptrB := symRun {} ptrWords 0x1000#64 14
def backWords : List (BitVec 32) := [0x000f8067#32]
shrincs_block backB := symRun {} backWords 0x32d8#64 1

structure Entry (im : Image) (start target ret dest : Word) : Prop where
  call : ∀ s : MachineState, s.pc = start →
    ∃ t, Steps im s 1 1 t ∧ t.pc = target ∧ t.getReg .x31 = ret ∧
      RegsPreserved [.x31] s t ∧ ∀ a, t.getMem a = s.getMem a
  mask : ret &&& ~~~1#64 = ret
  jump : ∀ s : MachineState, s.pc = ret →
    ∃ t, Steps im s 1 1 t ∧ t.pc = dest ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a

shrincs_block loCall := symRun {} [0x46800fef#32] 0x2e1c#64 1
shrincs_block loJump := symRun {} [0x05c0006f#32] 0x2e20#64 1

theorem loEntry (h : Linked im) : Entry im 0x2e1c 0x3284 0x2e20 0x2e7c :=
  ⟨fun s hp => ⟨_,symRun_sound loCall (CodeAt.sub h.lo 0 1 (by decide)) s hp trivial,rfl,rfl,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩,by decide,
   fun s hp => ⟨_,symRun_sound loJump (CodeAt.sub h.lo 1 1 (by decide)) s hp trivial,rfl,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩⟩

shrincs_block hiCall := symRun {} [0x00800fef#32] 0x327c#64 1
shrincs_block hiJump := symRun {} [0x05c0006f#32] 0x3280#64 1

theorem hiEntry (h : Linked im) : Entry im 0x327c 0x3284 0x3280 0x32dc :=
  ⟨fun s hp => ⟨_,symRun_sound hiCall (CodeAt.sub h.hi 0 1 (by decide)) s hp trivial,rfl,rfl,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩,by decide,
   fun s hp => ⟨_,symRun_sound hiJump (CodeAt.sub h.hi 1 1 (by decide)) s hp trivial,rfl,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩⟩

shrincs_block sideCall := symRun {} [0x46c00fef#32] 0x2e30#64 1
shrincs_block sideJump := symRun {} [0x4a80006f#32] 0x2e34#64 1

theorem sideEntry (h : Linked im) : Entry im 0x2e30 0x329c 0x2e34 0x32dc :=
  ⟨fun s hp => ⟨_,symRun_sound sideCall (CodeAt.sub h.lo 5 1 (by decide)) s hp trivial,rfl,rfl,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩,by decide,
   fun s hp => ⟨_,symRun_sound sideJump (CodeAt.sub h.lo 6 1 (by decide)) s hp trivial,rfl,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩⟩

theorem select_core (hc : Linked im) (s : MachineState) (hp : s.pc = 0x3284)
    {i st : Nat} (hi : i < 1024) (node : Here s i)
    (sel : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i+24))) 1).toNat = st%2) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = (if st%2 = 0 then 0x3294 else 0x2e24) ∧
      t.getReg .x7 = BitVec.ofNat 64 (stateAddr (2*i)) ∧ (t.getReg .x28).toNat = st%2 ∧
      RegsPreserved [.x7,.x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have c := CodeAt.sub hc.hi 2 4 (by decide)
  have step := symRun_sound selectB c s hp (by
    simp only [Result.obligs,selectB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,node.row,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let v := (extractWord32 (s.getMem (s.getReg .x9 + 24#64)) 1).zeroExtend 64
  have val : v.toNat = st%2 := by
    unfold v
    rw [node.row,bv_ofNat_add (stateAddr i) 24,← sel]
    simp; omega
  refine ⟨_,step,?_,?_,val,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · change (if v != 0#64 then 0x2e24#64 else 0x3294#64) = _
    have eq : v = 0#64 ↔ st%2 = 0 := by rw [← BitVec.toNat_inj,val]; rfl
    simp [bne_iff_ne,eq]
    split <;> split <;> first | rfl | omega
  · change (s.getReg .x8 <<< 7) + s.getReg .x18 = _
    rw [node.id,node.base]
    apply BitVec.eq_of_toNat_eq
    simp [stateAddr,Nat.shiftLeft_eq]; omega

theorem refs_core (hc : Linked im) (s : MachineState) (hp : s.pc = 0x3284)
    {d : Plan} {i st : Nat} {p : Nat × Nat} {q : List (Nat × Nat)}
    (hi : i < 1024) (node : Here s i) (cur : Cursor d s i st (p::q))
    (head : (s.getReg .x6).toNat = headAt s i)
    (cl : countAt s (stateAddr (2*i)) = (st+1)/2)
    (cr : countAt s (stateAddr (2*i+1)) = st/2)
    (lt : p.1 < (st+1)/2 ∧ p.2 < st/2) :
    ∃ t k, (k = 6 ∨ k = 7) ∧ Steps im s k k t ∧ t.pc = 0x329c ∧
      t.getReg .x7 = BitVec.ofNat 64 (stateAddr (2*i)) ∧ (t.getReg .x28).toNat = st%2 ∧
      t.getReg .x24 = BitVec.ofNat 64 (p.1+1) ∧ t.getReg .x25 = BitVec.ofNat 64 (p.2+1) ∧
      RegsPreserved [.x7,.x28,.x24,.x25] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u,ru,pu,base,v,gu,mu⟩ := select_core hc s hp (st := st) hi node (by rw [cur.1]; omega)
  obtain ⟨opp,own⟩ := cur.head.2 _ _ rfl
  have num : u.getReg .x6 = BitVec.ofNat 64 (headAt s i) := by
    rw [gu _ (by decide),← head]; simp
  rcases Nat.mod_two_eq_zero_or_one st with e|e
  · rw [if_pos e] at pu
    simp only [e, Nat.zero_ne_one,ite_false] at opp own
    have c := CodeAt.sub hc.hi 6 2 (by decide)
    have step := symRun_sound rightB c u pu (by
      simp only [Result.obligs,rightB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base,
        stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
        BitVec.toNat_add,BitVec.toNat_ofNat]
      omega)
    have g := SymState.regsPreserved (st := rightB.res.st) (clob := [.x24,.x25]) rfl u
      (rightB.res.pc.eval u)
    refine ⟨_,6,Or.inl rfl,ru.trans step,rfl,base,v,
      by rw [opp]; exact num,?_,gu.trans g (by decide) (by decide),mu⟩
    change (extractWord32 (u.getMem (u.getReg .x7 + 88#64)) 0).zeroExtend 64 = _
    rw [base,mu,bv_ofNat_add (stateAddr (2*i)) 88,
      show stateAddr (2*i)+88 = stateAddr (2*i+1)+24 by unfold stateAddr; omega,
      show p.2+1 = st/2 by omega,← cr,countAt]
    apply BitVec.eq_of_toNat_eq
    simp
  · rw [if_neg (by omega)] at pu
    simp only [e,ite_true] at opp own
    have c := CodeAt.sub hc.lo 2 3 (by decide)
    have step := symRun_sound leftB c u pu (by
      simp only [Result.obligs,leftB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base,
        stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
        BitVec.toNat_add,BitVec.toNat_ofNat]
      omega)
    have g := SymState.regsPreserved (st := leftB.res.st) (clob := [.x24,.x25]) rfl u
      (leftB.res.pc.eval u)
    refine ⟨_,7,Or.inr rfl,ru.trans step,rfl,base,v,
      ?_,by rw [opp]; exact num,gu.trans g (by decide) (by decide),mu⟩
    change (extractWord32 (u.getMem (u.getReg .x7 + 24#64)) 0).zeroExtend 64 = _
    rw [base,mu,bv_ofNat_add (stateAddr (2*i)) 24,show p.1+1 = (st+1)/2 by omega,← cl,countAt]
    apply BitVec.eq_of_toNat_eq
    simp

theorem ref_addrK (base : Word) (eb j : Nat) (h : base.toNat = eb) :
    base + (((BitVec.ofNat 64 (j+1) <<< 1) + BitVec.ofNat 64 (j+1)) <<< 3) +
      18446744073709551592#64 = BitVec.ofNat 64 (eb+24*j) := by
  rw [show base = BitVec.ofNat 64 eb by rw [← h]; simp,t24,bv_ofNat_add,
    show eb+24*(j+1) = eb+24*j+24 by omega,← bv_ofNat_add,BitVec.add_assoc]
  exact BitVec.add_zero _

theorem addressesW {pc : Word} (cp : CodeAt im (pc+196) ptrWords) (cf : CodeAt im (pc+252) flipCode)
    (s : MachineState) (hp : s.pc = pc+196)
    {d : Plan} {i st : Nat} {p : Nat × Nat} (hi : i < 1024)
    (base : s.getReg .x7 = BitVec.ofNat 64 (stateAddr (2*i))) (side : (s.getReg .x28).toNat = st%2)
    (left : s.getReg .x24 = BitVec.ofNat 64 (p.1+1)) (right : s.getReg .x25 = BitVec.ofNat 64 (p.2+1))
    (bl : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr (2*i)+8))) 0).toNat = d.entry (2*i))
    (br : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr (2*i+1)+8))) 0).toNat = d.entry (2*i+1)) :
    let l := BitVec.ofNat 64 (d.entry (2*i)+24*p.1)
    let r := BitVec.ofNat 64 (d.entry (2*i+1)+24*p.2)
    ∃ t k, (k = 14 ∨ k = 15) ∧ Steps im s k k t ∧ t.pc = pc+256 ∧
      t.getReg .x13 = l ∧ t.getReg .x14 = r ∧ t.getReg .x29 = (if st%2 = 1 then r else l) ∧
      RegsPreserved [.x13,.x14,.x29,.x30] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  intro l r
  have step := symRun_reloc ptrB rfl cp s hp (by
    simp only [Result.obligs,ptrB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let u := ptrB.res.st.toState s (ptrB.res.pc.eval s + (pc+196-4096#64))
  have g : RegsPreserved [.x13,.x14,.x29,.x30] s u := SymState.regsPreserved rfl s _
  have ul : u.getReg .x13 = l := by
    simp only [u,SymState.toState_getReg,ptrB.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,
      LoadKind.fromWord,base,left,bv_ofNat_add (stateAddr (2*i)) 8]
    apply ref_addrK
    rw [← bl]; simp; omega
  have ur : u.getReg .x14 = r := by
    simp only [u,SymState.toState_getReg,ptrB.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,
      LoadKind.fromWord,base,right,bv_ofNat_add (stateAddr (2*i)) 72,
      show stateAddr (2*i)+72 = stateAddr (2*i+1)+8 by unfold stateAddr; omega]
    apply ref_addrK
    rw [← br]; simp; omega
  have up : u.pc = if st%2 = 0 then pc+256 else pc+252 := by
    change (if s.getReg .x28 == 0#64 then 4156#64 else 4152#64) + (pc+196-4096#64) = _
    have eq : s.getReg .x28 = 0#64 ↔ st%2 = 0 := by rw [← BitVec.toNat_inj,side]; rfl
    by_cases z : s.getReg .x28 = 0#64
    · simpa [z,eq.mp z] using bv_reloc_off pc 196 4156 256 rfl
    · simpa [z,mt eq.mpr z] using bv_reloc_off pc 196 4152 252 rfl
  rcases Nat.mod_two_eq_zero_or_one st with e|e
  · rw [if_pos e] at up
    exact ⟨u,14,Or.inl rfl,step,up,ul,ur,by rw [if_neg (by omega)]; exact ul,g,fun _ => rfl⟩
  · rw [if_neg (by omega)] at up
    have z := symRun_reloc flipBlock rfl cf u up trivial
    have gt := SymState.regsPreserved (st := flipBlock.res.st) (clob := [.x29]) rfl u
      (flipBlock.res.pc.eval u + (pc+252-4096#64))
    exact ⟨_,15,Or.inr rfl,step.trans z,bv_reloc_off pc 252 4100 256 rfl,ul,ur,
      by rw [if_pos e]; exact ur,g.trans gt (by decide) (by decide),fun _ => rfl⟩


theorem finish {a b c e : Word} (h : Linked im) (link : Entry im a b c e)
    (s : MachineState) (hp : s.pc = 0x329c) (ret : s.getReg .x31 = c)
    {d : Plan} {i st : Nat} {p : Nat × Nat} (hi : i < 1024)
    (base : s.getReg .x7 = BitVec.ofNat 64 (stateAddr (2*i))) (side : (s.getReg .x28).toNat = st%2)
    (left : s.getReg .x24 = BitVec.ofNat 64 (p.1+1)) (right : s.getReg .x25 = BitVec.ofNat 64 (p.2+1))
    (bl : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr (2*i)+8))) 0).toNat = d.entry (2*i))
    (br : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr (2*i+1)+8))) 0).toNat = d.entry (2*i+1)) :
    let l := BitVec.ofNat 64 (d.entry (2*i)+24*p.1)
    let r := BitVec.ofNat 64 (d.entry (2*i+1)+24*p.2)
    ∃ t k, k ≤ 17 ∧ Steps im s k k t ∧ t.pc = e ∧
      t.getReg .x13 = l ∧ t.getReg .x14 = r ∧ t.getReg .x29 = (if st%2 = 1 then r else l) ∧
      RegsPreserved [.x13,.x14,.x29,.x30] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  intro l r
  obtain ⟨u,n,hn,ru,pu,x,y,z,gu,mu⟩ := addressesW (pc := 0x31d8)
    (CodeAt.sub h.hi 8 14 (by decide)) (CodeAt.sub h.hi 22 1 (by decide)) s hp hi base side left right bl br
  have rv := symRun_sound backB (CodeAt.sub h.hi 23 1 (by decide)) u pu trivial
  let v := backB.res.toState u
  have pv : v.pc = c := by
    change u.getReg .x31 &&& ~~~1#64 = _
    rw [gu _ (by decide),ret,link.mask]
  obtain ⟨t,rt,pt,gt,mt⟩ := link.jump v pv
  have gv : RegsPreserved [] u v := SymState.regsPreserved rfl u _
  have g : RegsPreserved [] u t := gv.trans gt (by decide) (by decide)
  exact ⟨t,_,by show n+1+1 ≤ 17; omega,(ru.trans rv).trans rt,pt,(g _ (by decide)).trans x,
    (g _ (by decide)).trans y,(g _ (by decide)).trans z,gu.trans g (by decide) (by decide),
    fun j => (mt j).trans (mu j)⟩

theorem run {pc ret : Word} (h : Linked im) (link : Entry im (pc+160) 0x3284 ret (pc+256)) :
    Packed.PairAt im pc := by
  intro s hp d i st p q hi node cur head cl cr lt bl br l r
  obtain ⟨v,rv,pv,addr,gv,mv⟩ := link.call s hp
  obtain ⟨u,n,hn,ru,pu,base,val,x,y,gu,mu⟩ := refs_core h v pv hi (node.keep gv (by decide))
    (cur.same mv) (by unfold headAt; rw [mv,gv _ (by decide)]; exact head)
    (by unfold countAt; rw [mv]; exact cl) (by unfold countAt; rw [mv]; exact cr) lt
  obtain ⟨t,m,hm,rt,pt,z,w,ptr,gt,mt⟩ := finish h link u pu ((gu _ (by decide)).trans addr)
    (d := d) (p := p) hi base val x y (by rw [mu,mv]; exact bl) (by rw [mu,mv]; exact br)
  have g : RegsPreserved [.x7,.x24,.x25,.x28,.x31] s u := gv.trans gu (by decide) (by decide)
  exact ⟨t,_,by show 1+n+m ≤ 25; omega,(rv.trans ru).trans rt,pt,(gt _ (by decide)).trans x,
    (gt _ (by decide)).trans y,z,w,ptr,g.trans gt (by decide) (by decide),
    fun j => ((mt j).trans (mu j)).trans (mv j)⟩

theorem side (h : Linked im) (s : MachineState) (hp : s.pc = 0x2e30)
    {d : Plan} {i st : Nat} {p : Nat × Nat} (hi : i < 1024)
    (base : s.getReg .x7 = BitVec.ofNat 64 (stateAddr (2*i))) (side : (s.getReg .x28).toNat = st%2)
    (left : s.getReg .x24 = BitVec.ofNat 64 (p.1+1)) (right : s.getReg .x25 = BitVec.ofNat 64 (p.2+1))
    (bl : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr (2*i)+8))) 0).toNat = d.entry (2*i))
    (br : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr (2*i+1)+8))) 0).toNat = d.entry (2*i+1)) :
    let l := BitVec.ofNat 64 (d.entry (2*i)+24*p.1)
    let r := BitVec.ofNat 64 (d.entry (2*i+1)+24*p.2)
    ∃ t k, k ≤ 18 ∧ Steps im s k k t ∧ t.pc = 0x32dc ∧
      t.getReg .x13 = l ∧ t.getReg .x14 = r ∧ t.getReg .x29 = (if st%2 = 1 then r else l) ∧
      RegsPreserved [.x13,.x14,.x29,.x30,.x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  intro l r
  obtain ⟨v,rv,pv,addr,gv,mv⟩ := (sideEntry h).call s hp
  obtain ⟨t,m,hm,rt,pt,x,y,z,gt,mt⟩ := finish h (sideEntry h) v pv addr (d := d) (p := p) (st := st) hi
    ((gv _ (by decide)).trans base) (by rw [gv _ (by decide)]; exact side)
    ((gv _ (by decide)).trans left) ((gv _ (by decide)).trans right)
    (by rw [mv]; exact bl) (by rw [mv]; exact br)
  exact ⟨t,_,by show 1+m ≤ 18; omega,rv.trans rt,pt,x,y,z,gv.trans gt (by decide) (by decide),
    fun j => (mt j).trans (mv j)⟩

end Pair

def sgSaveHead : List (BitVec 32) := [0x00d33023#32, 0x00e33423#32, 0x010c9393#32, 0xb54ff06f#32]
def sgHopUp : List (BitVec 32) := [0xe2dff0ef#32]
def sgTr : List (BitVec 32) := [0x000030b7#32, 0x38808093#32, 0x4690006f#32]
def sgTr2 : List (BitVec 32) := [0x000030b7#32, 0x38808093#32, 0x2e90006f#32]
def sgEntry : List (BitVec 32) := [0x5f80006f#32]

def ownerHoleW : List (BitVec 32) := [
  0x01390333#32,0x1ff37313#32,0x00631313#32,0x00930333#32,0x00033603#32,0x00833683#32,
  0x01033703#32,0x02033783#32,0x02833803#32,0x03033883#32,0x01099393#32,0x40038513#32,
  0x00040593#32,0x888ff0ef#32,0x08700693#32,0x544000ef#32,0x00aa3023#32,0x00ba3423#32,
  0x00ca3823#32,0x020a0a13#32,0x00198993#32,0x01000313#32,0xfa6994e3#32,0x0005c4b7#32,
  0x40048493#32,0x02000a93#32,0x000042b7#32,0x65c0006f#32]

/-- Yukon MG (ours): the walk's packet and hash (words 66-92) and F2's batch-fresh copy are one subroutine `sgS`
at 0x3e18 (packet with the walk's exit 0x3420, hash, `jalr x0,0(x15)`). Word 66 `jal x15,S` + `j 0x3350` (packet),
word 80 (pc+320) `jal x15,S+56` + `j 0x3350` (hash); words 68-79 hold prepare words, 82-92 F2's tail and 3 nops. -/
def sgCallP : List (BitVec 32) := [0x335007ef#32,0x0680006f#32]
def sgCallH : List (BitVec 32) := [0x335007ef#32,0x0300006f#32]
def sgPrepW : List (BitVec 32) := [0x0682b503#32,0x00004337#32,0x73130313#32,0x03200393#32,0xfa000893#32,
  0xd5cff0ef#32,0xf40f8813#32,0xfc0f8e93#32,0x0c02b503#32,0x08700313#32,0x03900393#32,0x3710006f#32]
def sgFreshW : List (BitVec 32) := [0x000c0613#32,0x000c8393#32,0x00080c93#32,0x000d8b13#32,0x000a0313#32,
  0x001a0a13#32,0x018a8a93#32,0x00008067#32,0x13#32,0x13#32,0x13#32]

/-- The C18 + P5a signer walk: `walkBody` with the `lhu` pop (word 64), the save head and stub jump (words 102-105),
the search entry (word 106), and split `indexSubCode`/`pubSubCode` calls + `ownerHoleW` (words 111-141). -/
def sgWalk := lookCode ++ downCode ++ gateCodeW ++ kindCode ++ leafCode ++
  Pair.high ++ popMarkedCode ++
  sgCallP ++ sgPrepW ++ sgCallH ++ sgFreshW ++
  (countCode ++ sgSaveHead ++ sgHopUp ++ ascendCode ++ ([0x42500eef#32,0x34c00eef#32,0x0740006f#32] ++ ownerHoleW))

theorem sgWalk_length : sgWalk.length = 142 := rfl

shrincs_block sgSaveHeadB := symRun { noAlias := true } sgSaveHead 0x3374#64 4
shrincs_block sgStubB := symRun { noAlias := true } kgStub 0x26d4#64 3
shrincs_block sgHopUpB := symRun {} sgHopUp 0x3384#64 1
shrincs_block sgTrB := symRun {} sgTr 0x26e0#64 3
shrincs_block sgTr2B := symRun {} sgTr2 0x26ec#64 3
shrincs_block sgEntryB := symRun {} sgEntry 0x20f4#64 1

theorem code_at_eq {a b : Word} {l : List (BitVec 32)} (h : CodeAt im a l) (e : a = b) : CodeAt im b l :=
  e ▸ h

shrincs_block callPB := symRun {} [0x335007ef#32] 0x32e4#64 1
shrincs_block callHB := symRun {} [0x335007ef#32] 0x331c#64 1
shrincs_block retPB := symRun {} [0x0680006f#32] 0x32e8#64 1
shrincs_block retHB := symRun {} [0x0300006f#32] 0x3320#64 1

/-- MG: S's hash from 0x3e50 returns through x15 = `r`, whose word jumps to the put at 0x3350. -/
theorem hashS (hS : CodeAt im 0x3e18 sgS) {r : Word}
    (hj : ∀ u : MachineState, u.pc = r → ∃ t, Steps im u 1 1 t ∧ t.pc = 0x3350 ∧ RegsPreserved [] u t ∧
      ∀ a, t.getMem a = u.getMem a)
    (s : MachineState) (hp : s.pc = 0x3e50) (x15 : s.getReg .x15 = r) (ev : r &&& ~~~1#64 = r)
    (base : s.getReg .x22 = 0x1000) (m : s.getReg .x23 = 135) {q : Query} (pkt : Packet s q) :
    Amt im s (hQuery q) 17 fun t a _ calls =>
      calls = 1 ∧ t.pc = 0x3350 ∧ t.getReg .x13 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x14 = nodeLo1 (merkleNodeOf a) ∧
      RegsPreserved [.x5,.x6,.x10,.x11,.x12,.x13,.x14] s t ∧ MemEqOutside [(0x1040,0x1060)] s t := by
  have z := hash_at (hash_blocksS (pc := 0x3d10) (code_at_eq hS (by decide))) s (by rw [hp]; decide) base m pkt
  rw [← bind_pure (hQuery q)]
  refine Amt.bind z (by decide) ?_
  rintro t a k c hk ⟨rfl,pt,lo,hi,gt,mt⟩
  have hf : fetch im t = some (.base (.JALR .x0 .x15 0)) :=
    (CodeAt.fetch_at (CodeAt.sub hS 27 1 (by decide)) 0 0x00078067#32 rfl t (by rw [pt]; decide)).trans rfl
  have hs : ordinaryStep t (.base (.JALR .x0 .x15 0)) =
      some (t.setPC (t.getReg .x15 &&& ~~~1#64)) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,signExtend12]
  rw [(gt _ (by decide)).trans x15,ev] at hs
  obtain ⟨v,sv,pv,gv,mv⟩ := hj (t.setPC r) rfl
  refine (Amt.steps (k1 := 2) (K := 0) ((Steps.step hf hs (Steps.refl _)).trans sv) le_rfl le_rfl
    (Amt.pure ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
  exact ⟨rfl,pv,(gv _ (by simp)).trans lo,(gv _ (by simp)).trans hi,fun x hx => (gv x (by simp)).trans (gt x hx),
    fun a ha => (mv a).trans (mt a ha)⟩

theorem packet_same {s t : MachineState} {q : Query} (h : Packet s q) (mem : ∀ a, t.getMem a = s.getMem a) :
    Packet t q :=
  let ⟨w,e,ws⟩ := h; ⟨w,e,fun j hj => (mem _).trans (ws j hj)⟩

/-- MG: the walk's hash entry (word 80, pc+320): `jal x15,S+56`, S's hash, `j 0x3350`. -/
theorem sg_hash (hw : CodeAt im 0x331c sgCallH) (hS : CodeAt im 0x3e18 sgS) (s : MachineState)
    (hp : s.pc = 0x31dc+320) : HashFrom im 0x31dc s := by
  intro base m q pkt
  have st := symRun_sound callHB (CodeAt.sub hw 0 1 (by decide)) s (by rw [hp]; decide) trivial
  have gu : RegsPreserved [.x15] s (callHB.res.toState s) := SymState.regsPreserved rfl s _
  have mu : ∀ a, (callHB.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have z := hashS hS (r := 0x3320) (fun u hu => ⟨_,symRun_sound retHB (CodeAt.sub hw 1 1 (by decide)) u hu trivial,
      rfl,SymState.regsPreserved rfl u _,SymState.memEq_of_nil rfl u _⟩)
    _ rfl rfl (by decide) ((gu _ (by decide)).trans base) ((gu _ (by decide)).trans m) (packet_same pkt mu)
  refine Amt.steps (k1 := 1) (K := 17) st le_rfl le_rfl (z.mono le_rfl ?_)
  rintro t a k c _ ⟨one,pt,lo,hi,gt,mt⟩
  exact ⟨one,by rw [pt]; decide,lo,hi,gu.trans gt (by decide) (by decide),fun x hx => (mt x hx).trans (mu x)⟩

/-- MG: the walk's packet (word 66): `jal x15,S`, S's packet; the hash returns to word 67 (`j 0x3350`). -/
theorem sg_pkt (hw : CodeAt im 0x32e4 sgCallP) (hS : CodeAt im 0x3e18 sgS) : PacketG im 0x31dc := by
  intro s i x y layer treeId hp hi node base l r ax lx bx ay ly by' tree v w vl vr k j header
  have st := symRun_sound callPB (CodeAt.sub hw 0 1 (by decide)) s (by rw [hp]; decide) trivial
  let u := callPB.res.toState s
  have gu : RegsPreserved [.x15] s u := SymState.regsPreserved rfl s _
  have mu : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨t,st2,pt,gt,mt,pkt⟩ := packet_atS (pc := 0x3d10) (code_at_eq hS (by decide)) u rfl hi
    (node.keep gu (by decide)) ((gu _ (by decide)).trans base) ((gu _ (by decide)).trans l)
    ((gu _ (by decide)).trans r) ax lx bx ay ly by' ((mu _).trans tree)
    ⟨(mu _).trans vl.1,(mu _).trans vl.2.1,vl.2.2⟩ ⟨(mu _).trans vr.1,(mu _).trans vr.2.1,vr.2.2⟩
    (fun h => (mu _).trans (header h))
  refine ⟨t,15,le_rfl,st.trans st2,fun h => by rw [pt,if_pos h]; decide,gu.trans gt (by decide) (by decide),
    fun a ha => (mt a ha).trans (mu a),fun h => ⟨pkt h,?_⟩⟩
  intro base' m' q pk
  have t15 : t.getReg .x15 = 0x32e8 := gt _ (by decide)
  refine (hashS hS (r := 0x32e8) (fun u hu => ⟨_,symRun_sound retPB (CodeAt.sub hw 1 1 (by decide)) u hu trivial,
      rfl,SymState.regsPreserved rfl u _,SymState.memEq_of_nil rfl u _⟩)
    t (by rw [pt,if_neg h]; decide) t15 (by decide) base' m' pk).mono (K' := 18) (by decide) ?_
  rintro t' a k c _ ⟨one,pt',lo,hi,gt',mt'⟩
  exact ⟨one,by rw [pt']; decide,lo,hi,fun x hx => gt' x fun h' => hx ((by decide : ∀ i ∈ [Reg.x5,.x6,.x10,.x11,
    .x12,.x13,.x14], i ∈ [Reg.x5,.x6,.x10,.x11,.x12,.x13,.x14,.x15]) x h'),mt'⟩

/-- C18: word 106 (0x3384) → 0x31b0 in one step; x1 = 0x3388, nothing else changes. -/
theorem hop_sg (h : CodeAt im 0x3384 sgHopUp) (hp : s.pc = 0x3384) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = 0x31b0 ∧ t.getReg .x1 = 0x3388 ∧ RegsPreserved [.x1] s t ∧
      ∀ a, t.getMem a = s.getMem a :=
  ⟨_,symRun_sound sgHopUpB h s hp trivial,rfl,rfl,SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _⟩

/-- C18: `sgTr` at 0x26e0 → the put at 0x3350 in three steps with x1 = 0x3388. -/
theorem tr_sg (h : CodeAt im 0x26e0 sgTr) (hp : s.pc = 0x26e0) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = 0x3350 ∧ t.getReg .x1 = 0x3388 ∧ RegsPreserved [.x1] s t ∧
      ∀ a, t.getMem a = s.getMem a :=
  ⟨_,symRun_sound sgTrB h s hp trivial,rfl,rfl,SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _⟩

/-- C18: the lower search's re-entry: 0x20f4 → `sgTr2` → the walk at 0x31dc in four steps, x1 = 0x3388. -/
theorem reentry_sg (h1 : CodeAt im 0x20f4 sgEntry) (h2 : CodeAt im 0x26ec sgTr2) (hp : s.pc = 0x20f4) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = 0x31dc ∧ t.getReg .x1 = 0x3388 ∧ RegsPreserved [.x1] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have r1 := symRun_sound sgEntryB h1 s hp trivial
  have r2 := symRun_sound sgTr2B h2 (sgEntryB.res.toState s) rfl trivial
  refine ⟨_,r1.trans r2,rfl,rfl,?_,?_⟩
  · have g1 : RegsPreserved [] s (sgEntryB.res.toState s) := SymState.regsPreserved rfl s _
    have g2 : RegsPreserved [.x1] (sgEntryB.res.toState s) (sgTr2B.res.toState (sgEntryB.res.toState s)) :=
      SymState.regsPreserved rfl _ _
    exact fun r hr => (g2 r hr).trans (g1 r (by simp))
  · exact fun a => ((SymState.memEq_of_nil rfl _ _) a).trans (SymState.memEq_of_nil rfl s _ a)

/-- C18: the save's head at 0x3374 and the stub at 0x26d4 return to x1. -/
theorem save_stub_run (h1 : CodeAt im 0x3374 sgSaveHead) (h2 : CodeAt im 0x26d4 kgStub)
    (s : MachineState) (hp : s.pc = 0x3374) (ret : Word) (hx1 : s.getReg .x1 = ret) (even : ret &&& ~~~1#64 = ret)
    (eb j : Nat) (ea : eb%8 = 0) (ez : eb+24*(j+1) ≤ MEMORY_BYTES)
    (e : PEnt) (ptr : s.getReg .x6 = BitVec.ofNat 64 (eb+24*j))
    (lo : s.getReg .x13 = nodeLo0 e.v) (hi : s.getReg .x14 = nodeLo1 e.v)
    (top : nodeHiBit e.v = 0)
    (l : s.getReg .x24 = BitVec.ofNat 64 e.li) (r : s.getReg .x25 = BitVec.ofNat 64 e.ri)
    (hl : e.li < 65536) (hr : e.ri < 65536) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = ret ∧ RegsPreserved [.x7] s t ∧
      MemEqOutside [(eb+24*j,eb+24*(j+1))] s t ∧ EntAt t eb j e ∧
      fld 32 t eb j = 0 ∧ fld 48 t eb j = 0 := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have step1 := symRun_sound sgSaveHeadB h1 s hp (by
    simp only [Result.obligs,sgSaveHeadB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr]
    simp only [accessValid,rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let u := sgSaveHeadB.res.st.toState s (sgSaveHeadB.res.pc.eval s)
  have pu : u.pc = 0x26d4 := rfl
  have u6 : u.getReg .x6 = BitVec.ofNat 64 (eb+24*j) := ptr
  have step2 := symRun_sound sgStubB h2 u pu (by
    simp only [Result.obligs,sgStubB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,u6]
    simp only [accessValid,rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let t := sgStubB.res.st.toState u (sgStubB.res.pc.eval u)
  have pack : (s.getReg .x24 ||| s.getReg .x25 <<< 16) =
      BitVec.ofNat 64 (2^16*e.ri+e.li) := by
    rw [l,r,BitVec.or_comm]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm,
      ← Nat.two_pow_add_eq_or_of_lt (by omega : e.li < 2^16)]
  let a := eb+24*j
  have mem (q : Word) : t.getMem q =
      if q = BitVec.ofNat 64 (a+16) then BitVec.ofNat 64 (2^16*e.ri+e.li)
      else if q = BitVec.ofNat 64 (a+8) then nodeLo1 e.v
      else if q = BitVec.ofNat 64 a then nodeLo0 e.v else s.getMem q := by
    simp only [t,u,SymState.toState_getMem,SymState.toState_getReg,sgStubB.res,sgSaveHeadB.res,memEval,
      Addr.eval,E.eval,BinOp.eval,ptr,bv_ofNat_add (eb+24*j) 8,bv_ofNat_add (eb+24*j) 16,lo,hi,a]
    simp only [RegFile.get,E.eval,BinOp.eval,ptr,BitVec.add_zero,bv_ofNat_add (eb+24*j) 16]
    rw [show (16#64).toNat % 64 = 16 from rfl,pack]
  have ne (x y : Nat) (h : x ≠ y) (hx : x ≤ 16) (hy : y ≤ 16) :
      ¬BitVec.ofNat 64 (a+x) = BitVec.ofNat 64 (a+y) := by
    unfold a
    rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
    omega
  have last : lw t eb j = 2^16*e.ri+e.li := by
    unfold lw
    rw [mem,if_pos rfl,bv_ofNat_toNat_of_lt (by omega)]
  have g1 : RegsPreserved [.x7] s u := SymState.regsPreserved rfl s _
  have g2 : RegsPreserved [.x7] u t := SymState.regsPreserved rfl u _
  have g : RegsPreserved [.x7] s t := g1.trans g2 (by decide) (fun _ h => h)
  refine ⟨t,step1.trans step2,?_,g,?_,⟨⟨?_,?_,top⟩,by rw [last]; omega,hl,hr⟩,?_,?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = ret
    rw [show u.getReg .x1 = s.getReg .x1 from g1 .x1 (by decide),hx1,even]
  · intro q h
    have hh : q.toNat < eb+24*j ∨ eb+24*(j+1) ≤ q.toNat := h _ (List.mem_cons_self ..)
    rw [mem,if_neg,if_neg,if_neg] <;> rintro rfl <;> unfold a at hh <;>
      rw [bv_ofNat_toNat_of_lt (by omega)] at hh <;> omega
  · change t.getMem (BitVec.ofNat 64 (a+0)) = _
    rw [mem,if_neg (ne 0 16 (by decide) (by decide) (by decide)),
      if_neg (ne 0 8 (by decide) (by decide) (by decide)),Nat.add_zero,if_pos rfl]
  · rw [mem,if_neg (ne 8 16 (by decide) (by decide) (by decide)),if_pos rfl]
  · unfold fld; rw [last]; omega
  · unfold fld; rw [last]; omega

/-- C18: the signer's save is a `SaveG` with two more steps and x1 = 0x3388. -/
theorem save_sg (h1 : CodeAt im 0x3374 sgSaveHead) (h2 : CodeAt im 0x26d4 kgStub) :
    SaveG im 0x3374 0x3388 2 := by
  intro s hp hx1 eb j ea ez e ptr lo hi top l r hl hr
  obtain ⟨t,st,pt,rest⟩ := save_stub_run h1 h2 s hp 0x3388 hx1 (by decide) eb j ea ez e ptr lo hi top l r hl hr
  exact ⟨t,st,pt.trans (by decide),rest⟩

/-- C18: the `lhu` pop is a `PopW`. -/
theorem pop_sg {pc : Word} (hc : CodeAt im pc popMarkedCode) : PopW im pc :=
  fun s hp a other side j ha az oa ol ds oz p q _ pending base idx ix lt ptr =>
    Sr.TopE.Select.pop_marked_run hc s hp a other side j ha az oa ol ds oz p q pending base idx ix lt ptr

private theorem put_runP5 (cc : CodeAt im 0x3350 countCode) (cs : SaveG im 0x3374 0x3388 2)
    (ca : CodeAt im 0x3388 ascendCode)
    (cf : CodeAt im 0x3398 [0x42500eef#32,0x34c00eef#32,0x0740006f#32])
    (hidx : CodeAt im 0x3fbc indexSubCode) (hpub : CodeAt im 0x36e8 pubSubCode) :
    PutG im 0x3350 0x3388 7 := by
  intro s i st m b eb other tip es ds e hp ra1 h a c
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨il,ih⟩ := h.node
  obtain ⟨ea,el,be⟩ := h.slab
  obtain ⟨ba,bz⟩ := h.buckets
  obtain ⟨ol,bo⟩ := h.sib
  have sep := h.sep
  have ac : a+64 ≤ c := by unfold a c stateAddr; omega
  have cz : c+64 ≤ 0x60000 := by unfold c stateAddr; omega
  obtain ⟨u,ru,pu,gu,u8,u9,u17,u15,u16,cnt,sel,mu,ent,nx,z⟩ :=
    stage_runG cc ((show (0x3350:Word)+36 = 0x3374 by decide) ▸ cs)
      ((show (0x3350:Word)+56 = 0x3388 by decide) ▸ ca) s hp ra1 i (st%2) eb es.length ih
      (by omega) ea el (by omega) h.id h.base (record tip es.length e) h.low h.high h.top
      h.left h.right h.tags.1 h.tags.2 h.small h.reg h.cnt h.ptr
  have keep (d : Nat) (hd : d ≤ 48) :
      u.getMem (BitVec.ofNat 64 (a+d)) = s.getMem (BitVec.ofNat 64 (a+d)) := by
    apply mu; simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have row : Packed.RowAt u a m b :=
    ⟨h.row.align,h.row.bound,by rw [show u.getMem (BitVec.ofNat 64 a) = _ from keep 0 (by decide)]; exact h.row.modulus,
      by rw [keep 8 (by decide)]; exact h.row.buckets,
      by rw [keep 48 (by decide)]; exact h.row.radix⟩
  have same (q : Nat) (hq : (eb ≤ q ∧ q < eb+24*es.length) ∨
      (other ≤ q ∧ q < other+24*ds.length) ∨ (b ≤ q ∧ q < b+8*m)) :
      u.getMem (BitVec.ofNat 64 q) = s.getMem (BitVec.ofNat 64 q) := by
    apply mu; simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have old : Payload s u eb es.length := payload_of_mem fun q h1 h2 => same q (Or.inl ⟨h1,h2⟩)
  have own := h.own.stage (t := u) ba bz (by omega) (by omega) (fun q hq => same q (by tauto))
  have opp := h.opp.stage (t := u) ba bz (by omega) bo (fun q hq => same q (Or.inr hq))
  let X := if st%2 = 0 then es++[e] else ds
  let Y := if st%2 = 0 then ds else es++[e]
  have x : (if st%2 = 0 then X else Y) = es++[e] := by by_cases h0 : st%2 = 0 <;> simp [X,Y,h0]
  have y : (if st%2 = 0 then Y else X) = ds := by by_cases h0 : st%2 = 0 <;> simp [X,Y,h0]
  have he : st/2 < if st%2 = 0 then X.length else Y.length := by
    rw [← apply_ite List.length,x,List.length_append]; simp [h.len]
  have r := read_publish_split cf (dst := 0x3414) (o1 := 3108#21) (o2 := 844#21) (o3 := 116#21)
    rfl (by decide) rfl (by decide) rfl (by decide) hidx hpub u (pu.trans (by decide))
    a m b eb other h.mod.1 h.mod.2 ba bz ea el ol row u9 X Y st X.length Y.length le_rfl le_rfl he
    u17 u16 (by rw [← h.len]; exact u15) (by have := h.small; have := h.len; omega) (by rw [← h.len]; exact nx)
  have dn : (if st%2 = 0 then min (st/2) Y.length else min (st/2+1) X.length) = ds.length := by
    have := h.len; have := h.dl; unfold X Y; by_cases h0 : st%2 = 0 <;> simp [h0] <;> omega
  have vn : ((es++[e]).getD es.length default).v = e.v := by simp [List.getD_eq_getElem?_getD]
  have dy : (if st%2 = 0 then Y.length else X.length) = ds.length := by rw [← apply_ite List.length,y]
  have pairs : newP m X Y st = putPairs m st (es++[e]) ds := by unfold X Y putPairs; split <;> rfl
  simp only [x,y,dy,dn,List.take_length,pairs] at r
  simp only [← h.len,vn] at r
  have own' : Queues u b m (st%2) eb (es++[e]) es.length := fun z hz => by
    rw [inResidue_append le_rfl]; exact own z hz
  obtain ⟨t,k,hk,rt,pt,gt,mt,qo,qd,side',ct,data,wait⟩ := r be bo sep own' opp h.valid
    ((gu _ (by decide)).trans h.low) ((gu _ (by decide)).trans h.high)
  have eq : t.getMem (BitVec.ofNat 64 (c+24)) = u.getMem (BitVec.ofNat 64 (c+24)) := by
    apply mt; simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,Packed.slot]
    have := Nat.mod_lt e.v.toNat h.mod.1
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  refine ⟨t,k,hk,?_,pt.trans (by decide),gu.trans gt (by decide) (by decide),
    (gt _ (by decide)).trans u8,(gt _ (by decide)).trans u9,?_,by rw [eq,sel],?_,?_,
    qo,qd,?_,⟨by omega,wait⟩⟩
  · rw [show 35+7+k = 18+2+(22+k) by omega,show 47+7+k = 18+2+(34+k) by omega]
    exact ru.trans rt
  · unfold countAt at cnt ⊢; rw [eq,cnt]
  · have hmod := Nat.mod_lt e.v.toNat h.mod.1
    intro q hq
    rw [mt,mu]
    · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at hq ⊢; omega
    · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,Packed.slot] at hq ⊢; omega
  · exact data.entries (by simp) (h.saved.extend old ent z)
  · unfold countAt; rw [congrArg BitVec.toNat ct,keep _ (by decide)]

/-- C18 + P5a: the signer walk at 0x31dc with stub, `indexSubCode`, `pubSubCode` is a `WalkW` (xp 7, x1 = 0x3388). -/
theorem walk_sg (hc : CodeAt im 0x31dc sgWalk) (low : CodeAt im 0x2e1c Pair.low)
    (stub : CodeAt im 0x26d4 kgStub)
    (hidx : CodeAt im 0x3fbc indexSubCode) (hpub : CodeAt im 0x36e8 pubSubCode) (hS : CodeAt im 0x3e18 sgS) :
    WalkW im 0x31dc 0x3388 7 :=
  ⟨⟨code_at_eq (CodeAt.sub hc 0 2 (by decide)) (by decide),
     code_at_eq (CodeAt.sub hc 2 5 (by decide)) (by decide),
     code_at_eq (CodeAt.sub hc 7 3 (by decide)) (by decide),
     (let h : Pair.Linked im := ⟨low,CodeAt.sub hc 40 24 (by decide)⟩
      Pair.run h (Pair.hiEntry h)),
     pop_sg (code_at_eq (CodeAt.sub hc 64 2 (by decide)) (by decide))⟩,
    code_at_eq (CodeAt.sub hc 10 2 (by decide)) (by decide),
    code_at_eq (CodeAt.sub hc 12 28 (by decide)) (by decide),
    sg_pkt (code_at_eq (CodeAt.sub hc 66 2 (by decide)) (by decide)) hS,
    fun s hp => sg_hash (code_at_eq (CodeAt.sub hc 80 2 (by decide)) (by decide)) hS s hp,
    put_runP5 (code_at_eq (CodeAt.sub hc 93 9 (by decide)) (by decide))
      (save_sg (code_at_eq (CodeAt.sub hc 102 4 (by decide)) (by decide)) stub)
      (code_at_eq (CodeAt.sub hc 107 4 (by decide)) (by decide))
      (code_at_eq (CodeAt.sub hc 111 3 (by decide)) (by decide)) hidx hpub,
    by decide⟩

/-- C18 + P5a: the grid's / return block's put through `sgTr`: x1 = 0x3388 at 0x3350. -/
theorem put_sg (hc : CodeAt im 0x31dc sgWalk) (low : CodeAt im 0x2e1c Pair.low)
    (stub : CodeAt im 0x26d4 kgStub)
    (hidx : CodeAt im 0x3fbc indexSubCode) (hpub : CodeAt im 0x36e8 pubSubCode) :
    PutG im 0x3350 0x3388 7 :=
  put_runP5 (code_at_eq (CodeAt.sub hc 93 9 (by decide)) (by decide))
    (save_sg (code_at_eq (CodeAt.sub hc 102 4 (by decide)) (by decide)) stub)
    (code_at_eq (CodeAt.sub hc 107 4 (by decide)) (by decide))
    (code_at_eq (CodeAt.sub hc 111 3 (by decide)) (by decide)) hidx hpub

/-- C18: `PutInput` holds again after a step that changes only x1 and no memory (`sgTr`). -/
theorem _root_.ShrincsGolfCandidate.S2769.Machine.Sr.Packed.PutInput.x1 {s t : MachineState} {i st m b eb other : Nat} {tip : Bool} {es ds : List PEnt} {e : PEnt}
    (h : PutInput s i st m b eb other tip es ds e) (g : RegsPreserved [.x1] s t)
    (mem : ∀ a, t.getMem a = s.getMem a) : PutInput t i st m b eb other tip es ds e :=
  { h with
    row := ⟨h.row.align,h.row.bound,by rw [mem]; exact h.row.modulus,by rw [mem]; exact h.row.buckets,
      by rw [mem]; exact h.row.radix⟩
    id := (g _ (by decide)).trans h.id
    reg := (g _ (by decide)).trans h.reg
    base := (g _ (by decide)).trans h.base
    cnt := by unfold countAt; rw [mem]; exact h.cnt
    ptr := by rw [mem]; exact h.ptr
    saved := h.saved.same mem
    own := h.own.same mem
    opp := h.opp.same mem
    low := (g _ (by decide)).trans h.low
    high := (g _ (by decide)).trans h.high
    left := (g _ (by decide)).trans h.left
    right := (g _ (by decide)).trans h.right }

/-- C18: the grid's put entered at `pc` with any x1: `PutS`'s contract with `xp` more steps, exit 0x3414 and x1
clobbered. -/
def PutT (im : Image) (pc : Word) (xp : Nat) : Prop :=
  ∀ (s : MachineState) (i st m b eb other : Nat) (tip : Bool) (es ds : List PEnt) (e : PEnt),
    s.pc = pc → PutInput s i st m b eb other tip es ds e →
    let a := stateAddr i
    let c := stateAddr (2*i+st%2)
    ∃ t k, (k = 7 ∨ k = 13) ∧ Steps im s (35+xp+k) (47+xp+k) t ∧ t.pc = 0x3414 ∧
      RegsPreserved [.x1,.x6,.x7,.x8,.x9,.x13,.x14,.x15,.x16,.x17,.x28,.x29] s t ∧
      t.getReg .x8 = BitVec.ofNat 64 i ∧ t.getReg .x9 = BitVec.ofNat 64 a ∧
      countAt t c = es.length+1 ∧
      extractWord32 (t.getMem (BitVec.ofNat 64 (c+24))) 1 =
        extractWord32 (s.getMem (BitVec.ofNat 64 (c+24))) 1 ∧
      MemEqOutside [(c+24,c+32),(a+24,a+40),(eb,eb+24*(es.length+1)),(b,b+8*m)] s t ∧
      Saved t eb tip (es++[e]) ∧ Queues t b m (st%2) eb (es++[e]) (es.length+1) ∧
      Queues t b m (1-st%2) other ds ds.length ∧ countAt t a = countAt s a ∧
      Pending t a (st%2) es.length other (putPairs m st (es++[e]) ds)

/-- C18 + P5a: `sgTr` (3 steps, x1 = 0x3388) then the walk's put (`PutG`, 7 more steps). -/
theorem put_tr (tr : CodeAt im 0x26e0 sgTr) (put : PutG im 0x3350 0x3388 7) : PutT im 0x26e0 10 := by
  intro s i st m b eb other tip es ds e hp h a c
  obtain ⟨u,ru,pu,xu,gu,mu⟩ := tr_sg tr hp
  obtain ⟨t,k,hk,rt,pt,gt,t8,t9,ct,sel,mt,sv,qo,qd,ca,wait⟩ :=
    put u i st m b eb other tip es ds e pu xu (h.x1 gu mu)
  refine ⟨t,k,hk,?_,pt.trans (by decide),?_,t8,t9,ct,by rw [sel,mu],
    fun q hq => (mt q hq).trans (mu q),sv,qo,qd,by unfold countAt at ca ⊢; rw [ca,mu],wait⟩
  · rw [show 35+10+k = 3+(35+7+k) by omega,show 47+10+k = 3+(47+7+k) by omega]
    exact ru.trans rt
  · intro r hr
    have h1 : r ≠ .x1 := fun e => hr (by simp [e])
    exact (gt r (fun hm => hr (List.mem_cons_of_mem _ hm))).trans (gu r (by simp [h1]))

end ShrincsGolfCandidate.S2769.Machine.Sr.C18

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Packed.Setup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2769.Scheme
open Survive

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

variable {im : Image} {pc : Word} {a tree : Nat} {s t : MachineState} {ends : List (List Node)}

/-- Yukon C18: `top_entry_gen` that also carries x1 (set by the walk's word 106 before the clear). -/
theorem top_entry_gen1 {c ra : Word} {P k : Nat} (clear : CodeAt im c clearCode) (last : CodeAt im (c+12) topCode)
    (word : s.getReg .x12 = W tree) (e : StagedEnds d3.top s ends)
    (pre : ∃ u, Steps im s P P u ∧ u.getReg .x2 = s.getReg .x2 ∧ u.getReg .x12 = s.getReg .x12 ∧
      MemEqOutside [(0x40000,(plan 3 0).rowEnd)] s u ∧ LinearRows (plan 3 0) u ∧ Zeroed (plan 3 0) u ∧
      u.getReg .x6 = W ((plan 3 0).bucket 1) ∧ u.getReg .x7 = W (plan 3 0).clearEnd ∧
      ∃ w, Steps im u k k w ∧ w.pc = c ∧ w.getReg .x1 = ra ∧ RegsPreserved [.x27,.x1] u w ∧
        ∀ a, w.getMem a = u.getMem a) :
    ∃ t, Steps im s (P+k+1619579) (P+k+1619579) t ∧ t.pc = c+44 ∧ t.getReg .x1 = ra ∧
      Entered s t tree ends := by
  obtain ⟨u,ru,g2,g12,mu,rows,empty,x,y,w,rw,pw,w1,gw,hm⟩ := pre
  have desc := rows.descriptors (staged e mu)
  obtain ⟨start,stop,_,_⟩ := top_bounds
  change u.getReg .x6 = W (d3.bucket 1) at x
  change u.getReg .x7 = W d3.top.clearEnd at y
  rw [start] at x
  rw [stop] at y
  have x' : w.getReg .x6 = W 0x98ec00 := (gw _ (by decide)).trans x
  have y' : w.getReg .x7 = W 0xdad288 := (gw _ (by decide)).trans y
  obtain ⟨v,rv,pv,_,gv,zero,mv⟩ := clear_run clear 539857 (by decide) 0x98ec00 0xdad288
    (by decide) (by decide) (by decide) w pw x' y'
  have pktX1 : ∃ t, Steps im v 8 8 t ∧ t.pc = (c+12)+32 ∧ t.getReg .x2 = v.getReg .x2 ∧
      t.getReg .x1 = v.getReg .x1 ∧ t.getReg .x8 = 1 ∧ t.getReg .x9 = W (stateAddr 1) ∧
      t.getReg .x18 = 0x40000 ∧ t.getReg .x22 = 0x1000 ∧ t.getReg .x23 = 135 ∧
      t.getMem 0x1008 = v.getReg .x12 ∧ t.getMem 0x1030 = 0 ∧ t.getMem 0x1038 = 0 ∧
      MemEqOutside [(0x1000,0x1060)] v t := by
    refine ⟨_,symRun_reloc topBlock (by decide) last v pv (by
      simp only [Result.obligs,topBlock.res,Oblig.all]),bv_reloc_pc0 (c+12) 32,rfl,rfl,rfl,rfl,
      rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    intro q hq
    have b : q.toNat < 0x1000 ∨ 0x1060 ≤ q.toNat := hq _ (List.mem_cons_self ..)
    rw [SymState.toState_getMem,memEval_eq_of_ne]
    intro kv he
    simp only [topBlock.res,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl <;> intro eq <;> subst q <;> simp only [Addr.eval] at b <;> revert b <;> decide
  obtain ⟨t,rt,pt,sp,ra,root,row,base,hash,rad,tw,z6,z7,mt⟩ := pktX1
  have same (j : Nat) (jl : 0x40000 ≤ j) (jh : j < 0x100000) : t.getMem (W j) = u.getMem (W j) := by
    rw [mt,mv,hm] <;> rw [W,bv_ofNat_toNat_of_lt (by omega)] <;> simp <;> omega
  have addr (i o : Nat) (ih : i < 2*(plan 3 0).width) (oh : o < 64) :
      t.getMem (W (stateAddr i+o)) = u.getMem (W (stateAddr i+o)) := by
    have := (plan 3 0).bounds
    apply same <;> unfold stateAddr <;> omega
  have frame : RowFrame (plan 3 0) u t :=
    ⟨fun i ih o oh _ => addr i o ih oh,fun j jl jh => same _ (by omega) jh⟩
  have desc' := frame.descriptors desc
  have run := ((ru.trans rw).trans rv).trans rt
  rw [show P + k + 3*539857 + 8 = P+k+1619579 by omega] at run
  refine ⟨t,run,pt.trans (BitVec.add_assoc c 12 32),ra.trans ((gv _ (by decide)).trans w1),
    ⟨sp.trans ((gv _ (by decide)).trans ((gw _ (by decide)).trans g2)),?_,root,row,base,hash,rad,
      tw.trans ((gv _ (by decide)).trans ((gw _ (by decide)).trans (g12.trans word))),z6,z7,desc',?_⟩⟩
  · intro p outside
    change MemEqOutside [(0x40000,0x50000)] s u at mu
    simp only [ranges,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at outside
    rw [mt,mv,hm,mu] <;> simp <;> omega
  · apply WalkPlan.init_tree (plan_valid 3 0) _ _ desc'.1
    · intro i il ih
      change t.getMem (W (stateAddr i+24)) = 0 ∧ t.getMem (W (stateAddr i+32)) = 0
      rw [addr i 24 ih (by decide),addr i 32 ih (by decide)]
      exact empty i il ih
    · change ∀ j < (d3.top.clearEnd-d3.bucket 1)/8, t.getMem (W (d3.bucket 1+8*j)) = 0
      rw [start,stop]
      intro j hj
      change j < 539857 at hj
      rw [mt,zero j hj]
      rw [W,bv_ofNat_toNat_of_lt (by omega)]; simp; omega

end ShrincsGolfCandidate.S2769.Machine.Sr.Packed.Setup

namespace ShrincsGolfCandidate.S2769.Machine.Sr.TopE
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs Packed.Setup

/-- Yukon C18: `ms_core_gen` for a `WalkW` walk entered with x1 = its `ra`. -/
theorem ms_core_genW {im : Image} {fill ra : Word} {xp : Nat} {s : MachineState} {tree m n P B : Nat}
    {ends : List (List Node)} {l r : Tr} {done : MachineState → Option (VT × VT) → Prop}
    (walk : Packed.WalkW im fill ra xp) (back : Packed.LoopBack im fill)
    (sp : 0xf91000 ≤ (s.getReg .x2).toNat)
    (pre : ∃ v, Steps im s P P v ∧ v.pc = fill ∧ v.getReg .x1 = ra ∧ Entered s v tree ends)
    (shape : htShape 3 = .join m n l r) (room : 192*(l.hardAt+r.hardAt) ≤ B)
    (exits : HandlersB B im fill s tree ends m n l r done) :
    Amt im s (searchP (htCtx 3 tree ends) (htShape 3) (htHeight 3)) (P+(B+512))
      fun t z _ calls => done t z ∧ calls ≤ l.hardAt+r.hardAt := by
  obtain ⟨v,prefixRun,pv,ra1,init⟩ := pre
  have input := init.init
  rw [shape] at input
  refine Amt.steps prefixRun le_rfl le_rfl ?_
  exact Top.top_spec_treeW tree (d := d3) walk back shape (plan_valid 3 0) init.desc pv init.root init.row
    init.base init.packet init.radix (by rw [init.sp]; exact sp) ra1 init.word init.z6 init.z7 input room done
    (fun u b p q => exits.accept v u b p q init) (fun u b => exits.batch v u b init)

end ShrincsGolfCandidate.S2769.Machine.Sr.TopE

-- Modified 2026-12-21 (Yukon, P5a / S-MOD-SELECT + S-TWINS-16W: shared 20w/13w modular slot indexer and 16w twins unpack; ownerCode tail relocated into freed holes; ours)
-- Yukon, C18: the signer's fallback calls the lazy walk's pieces (idea: RKursatV, submission 979dcf0d, change 18).

namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option maxHeartbeats 600000



namespace Sr.TopE.Select.Fallback
open Packed UO UO.Retry.Twins
open Packed.Setup (d3)
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxHeartbeats 900000
set_option maxRecDepth 8000

variable {im : Image} {pc : Word} {s t u orig : MachineState} {i j eb n : Nat}
  {d : WalkPlan} {es : List PEnt} {ys : List (List Node)} {k x cap : Nat}
  {m : Nat} {l r : Tr} {st nl nr : Nat} {p : Nat × Nat} {q : List (Nat × Nat)}
  {L R : PSt} {aux : MachineState → Nat → Prop}

/-- C18: `query_leaf` from the hash blocks only (the walk's packet differs from the old fallback's). -/
theorem query_leafH (hc : ∀ s : MachineState, s.pc = pc+320 → HashFrom im pc s) (code : CodeAt im (pc+48) leafCode) (s : MachineState) (hp : s.pc = pc+48)
    {d : WalkPlan} {ends : List (List Node)} {i k x cap n : Nat}
    (rows : Rows d s ends (.tip cap) i k x)
    (ht : k = 0 ∨ k = 1 ∧ htDeep d.layer ≤ 2*x) (hn : n < 128)
    (node : Here s i) (base : s.getReg .x22 = 0x1000) (m : s.getReg .x23 = 135)
    (tree : s.getMem 0x1008 = BitVec.ofNat 64 d.tree)
    (nonce : s.getReg .x6 = BitVec.ofNat 64 n)
    (ptr : s.getReg .x7 = s.getMem (BitVec.ofNat 64 (stateAddr i+40))) :
    Amt im s (tipP (htCtx d.layer d.tree ends) k x n) 46 fun t e _ calls =>
      calls = 1 ∧ t.pc = pc+372 ∧ Ready t true n e ∧
      RegsPreserved askClob s t ∧ MemEqOutside askRange s t := by
  have bounds := d.bounds
  let lf := leafAtIdx d.layer k x
  obtain ⟨_,hi,_,hl,hdr,addr,len,nds⟩ := rows
  rw [addr] at ptr
  have ends3 : ∃ a b c, ends.getD lf [] = [a,b,c] := by
    change (ends.getD lf []).length = 3 at len
    generalize ends.getD lf [] = es at len ⊢
    obtain ⟨a,es,rfl⟩ := List.exists_cons_of_ne_nil (show es ≠ [] by intro e; simp [e] at len)
    obtain ⟨b,es,rfl⟩ := List.exists_cons_of_ne_nil (show es ≠ [] by intro e; simp [e] at len)
    obtain ⟨c,es,rfl⟩ := List.exists_cons_of_ne_nil (show es ≠ [] by intro e; simp [e] at len)
    simp at len
    exact ⟨a,b,c,by rw [len]⟩
  obtain ⟨a,b,c,h3⟩ := ends3
  unfold lf at h3
  rw [h3] at nds
  obtain ⟨u,ru,pu,lu,rr,gu,mu,pkt⟩ := packet_leaf (layer := d.layer) (lf := lf) code s hp (by omega) (by omega) hn node base tree nonce ptr hdr
    a b c (by rw [ptr]; exact nds 0 (by decide))
    (by rw [ptr,bv_ofNat_add _ 24]; exact nds 1 (by decide))
    (by rw [ptr,bv_ofNat_add _ 48]; exact nds 2 (by decide))
  have p := hc u pu ((gu _ (by decide)).trans base) ((gu _ (by decide)).trans m) pkt
  simp only [tipP,htCtx,if_pos ht,h3,pure_bind]
  refine Amt.steps (k1 := 28) (K := 18) ru le_rfl le_rfl (Amt.bind p le_rfl ?_)
  rintro t ans cost calls _ ⟨rfl,pt,lo,high,gt,mt⟩
  have valid := inMerkle_merkleNodeOf ans
  refine Amt.pure ⟨rfl,pt,⟨valid,merkle_hiBit_zero valid,lo,high,(gt _ (by decide)).trans lu,
    (gt _ (by decide)).trans rr,by simp [record]; omega⟩,
    gu.trans gt (by decide) (by decide),?_⟩
  intro a ha
  rw [mt,mu]
  all_goals
    simp only [askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at ha ⊢
    omega


variable {tip : Bool}
variable {start : Nat}

namespace C18

/-! Yukon, C18: the signer's fallback calls the lazy walk's pieces (idea: RKursatV, submission 979dcf0d,
change 18).  Generated by C18/tools/c18_fbport.py from U3's keygen `section FallbackK` (our K18): block at
P = 0x39a0 (27 words: K18's block without the stub), walk at P+VK = 0x31dc, the stub at P+SK = 0x26d4, HALF at
P+108, NEXT at P+336, the advance at P+QK+480 = P+112 (F1's 56-word advance, back jumps to LOOP = P+32). -/
section FallbackK

variable {P : Word}

/-- K18 (idea: RKursatV, submission 979dcf0d, change 18): the keygen batch block, 30 words. Entry (7) and
`jal x1,LOOP` (x1 = LOOP for every walk call); LOOP: the limit test (to NEXT = +352), the kind test, the tip call
(`addi x7,x27,0; jal` to the walk's tip piece); JOIN: the queue head (to HALF = +120), the pair index, the child
base and side, the partners by default-then-`bne`, the call of the walk's ptr piece; STUB = the walk's words
105/106 and `jalr x0,0(x1)`. -/
def blockK : List (BitVec 32) := [
  0x00040937#32,0x00641493#32,0x012484b3#32,0x00001b37#32,0x08700b93#32,0x0284bd83#32,0x000b3423#32,
  0x004000ef#32,
  0x0184e303#32,0x0004e383#32,0x12737463#32,
  0x000d8663#32,0x000d8393#32,0x839ff06f#32,
  0x0204e303#32,0x02030863#32,
  0x001d0a13#32,0x001a5a13#32,0x00741393#32,0x012383b3#32,0x01c4ee03#32,0x000a0c13#32,0x00030c93#32,
  0x000e1663#32,
  0x00030c13#32,0x000a0c93#32,
  0xc28ff06f#32]

theorem blockK_length : blockK.length = 27 := rfl

def SK : Word := 0xffffffffffffed34#64

def VK : Word := 0xfffffffffffff83c#64

def saveHeadK : List (BitVec 32) := Sr.C18.sgSaveHead

structure WalkK (im : Image) (P : Word) : Prop where
  hash : ∀ s : MachineState, s.pc = P+VK+320 → HashFrom im (P+VK) s
  pkt : PacketG im (P+VK)
  fex : CodeAt im (P+VK+328) fExit
  leaf : CodeAt im (P+VK+48) leafCode
  fixed : P = 0x39a0
  pair : Sr.C18.Pair.Linked im
  pop : CodeAt im (P+VK+256) popMarkedCode
  count : CodeAt im (P+VK+372) countCode
  save : CodeAt im (P+VK+408) saveHeadK
  /-- C18: the stub (`or; sd; jalr x0,0(x1)`) is outside the block, at P+SK. -/
  stub : CodeAt im (P+SK) kgStub
  idx : CodeAt im (P+1564) indexSubCode
  pub : CodeAt im (P-696) pubSubCode

structure ContextK (s : MachineState) (i : Nat) (P : Word) : Prop extends Context s i where
  link : s.getReg .x1 = P+32

shrincs_block enterTwoK := symRun {} [0x0284bd83#32,0x000b3423#32] 0x1000#64 2
shrincs_block loopK := symRun {} [0x0184e303#32,0x0004e383#32,0x12737463#32] 0x1000#64 3
shrincs_block kindK := symRun {} [0x000d8663#32] 0x1000#64 1
shrincs_block tipJumpK := symRun {} [0x000d8393#32,0x839ff06f#32] 0x1000#64 2
shrincs_block joinHeadK := symRun {} [0x0204e303#32,0x02030863#32] 0x1000#64 2
shrincs_block joinSetK := symRun {} [0x001d0a13#32,0x001a5a13#32,0x00741393#32,0x012383b3#32,
  0x01c4ee03#32,0x000a0c13#32,0x00030c93#32,0x000e1663#32] 0x1000#64 8
shrincs_block swapK := symRun {} [0x00030c13#32,0x000a0c93#32] 0x1000#64 2
shrincs_block ptrJumpK := symRun {} [0xc28ff06f#32] 0x1000#64 1
shrincs_block saveHeadKB := symRun { noAlias := true } saveHeadK 0x1000#64 4
shrincs_block stubKB := symRun { noAlias := true } [0x007c63b3#32,0x00733823#32] 0x1000#64 2

theorem enterK (hc : CodeAt im P blockK) (hp : s.pc = P)
    (hi : i < 2048) (id : s.getReg .x8 = W i) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = P+32 ∧ ContextK t i P ∧
      RegsPreserved [.x1,.x9,.x18,.x22,.x23,.x27] s t ∧ MemEqOutside [(0x1008,0x1010)] s t := by
  have link : CodeAt im P (enterCode.take 5) := by
    rw [← BitVec.add_zero P]; exact CodeAt.sub hc 0 5 (by decide)
  have run := symRun_reloc enterBlock rfl link s hp trivial
  let v := enterBlock.res.st.toState s (enterBlock.res.pc.eval s + (P-4096#64))
  have pv : v.pc = P+20 := bv_reloc_pc0 P 20
  have gv : RegsPreserved [.x9,.x18,.x22,.x23] s v := SymState.regsPreserved rfl s _
  have row : v.getReg .x9 = W (stateAddr i) := by
    change (s.getReg .x8 <<< 6) + 0x40000#64 = _
    rw [id,BitVec.add_comm]
    unfold W stateAddr
    rw [← bv_ofNat_add]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftLeft_eq]; omega
  have c : CodeAt im (P+20) [0x0284bd83#32,0x000b3423#32] := CodeAt.sub hc 5 2 (by decide)
  have buf : v.getReg .x22 = 0x1000#64 := rfl
  have step := symRun_reloc enterTwoK rfl c v pv (by
    simp only [Result.obligs,enterTwoK.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,buf,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    norm_num; omega)
  let w := enterTwoK.res.st.toState v (enterTwoK.res.pc.eval v + (P+20-4096#64))
  have pw : w.pc = P+28 := bv_reloc_off P 20 4104 28 rfl
  have gw : RegsPreserved [.x27] v w := SymState.regsPreserved rfl v _
  have far : BitVec.ofNat 64 (stateAddr i+40) ≠ 4104#64 := by
    intro he; have := congrArg BitVec.toNat he; simp [stateAddr] at this; omega
  have memw (j : Word) : w.getMem j = if j = 4104#64 then 0 else v.getMem j := by
    simp [w,SymState.toState_getMem,enterTwoK.res,memEval,Addr.eval,E.eval]
    rfl
  have hf : fetch im w = some (.base (.JAL .x1 4#21)) :=
    (CodeAt.fetch_at hc 7 0x004000ef#32 rfl w (by rw [pw]; rfl)).trans rfl
  let z := (w.setReg .x1 (w.pc+4#64)).setPC (w.pc+signExtend21 4#21)
  have call : Steps im w 1 1 z := Steps.of_jal_ra hf
  have pz : z.pc = P+32 := by
    change w.pc+signExtend21 4#21 = _; rw [pw,BitVec.add_assoc]; rfl
  have gz : RegsPreserved [.x1] w z := setReg_regsPreserved (clob := [.x1]) (rd := .x1) (by decide) w _
  have ra : z.getReg .x1 = P+32 := by
    change (w.setReg .x1 (w.pc+4#64)).getReg .x1 = _
    rw [MachineState.getReg_setReg_eq (by decide),pw,BitVec.add_assoc]; rfl
  have mz (j : Word) : z.getMem j = w.getMem j := rfl
  have g : RegsPreserved [.x1,.x9,.x18,.x22,.x23,.x27] s z :=
    (gv.trans (c := [.x9,.x18,.x22,.x23,.x27]) gw (by decide) (by decide)).trans gz (by decide) (by decide)
  have kind : v.getMem (v.getReg .x9 + 40#64) = v.getMem (W (stateAddr i+40)) := by
    unfold W at row ⊢
    rw [row,bv_ofNat_add (stateAddr i) 40]
  refine ⟨z,(run.trans step).trans call,pz,⟨⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩,ra⟩,g,?_⟩
  · rw [gz _ (by decide),gw _ (by decide),gv _ (by decide)]; exact id
  · rw [gz _ (by decide),gw _ (by decide)]; exact row
  · rfl
  · rfl
  · rfl
  · rw [mz,memw]; simp
  · rw [gz _ (by decide),mz,memw,if_neg far]
    exact kind
  · intro j hj
    rw [mz,memw,if_neg]
    · rfl
    intro e; subst j; exact absurd (hj _ (List.mem_cons_self ..)) (by decide)

theorem gateK (hc : CodeAt im P blockK) (hp : s.pc = P+32)
    (hi : i < 2048) (a : Context s i)
    (cnt : countAt s (stateAddr i) = n)
    (limit : (extractWord32 (s.getMem (W (stateAddr i))) 0).toNat = cap) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = (if n < cap then P+44 else P+336) ∧
      t.getReg .x6 = W n ∧ RegsPreserved [.x6,.x7] s t ∧
      ∀ p, t.getMem p = s.getMem p := by
  have c : CodeAt im (P+32) [0x0184e303#32,0x0004e383#32,0x12737463#32] := CodeAt.sub hc 8 3 (by decide)
  have step := symRun_reloc loopK rfl c s hp (by
    simp only [Result.obligs,loopK.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a.row,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let v := (extractWord32 (s.getMem (s.getReg .x9 + 24#64)) 0).zeroExtend 64
  let w := (extractWord32 (s.getMem (s.getReg .x9)) 0).zeroExtend 64
  have vn : v.toNat = n := by
    unfold v
    rw [a.row,bv_ofNat_add (stateAddr i) 24,← cnt,countAt]
    simp; omega
  have wc : w.toNat = cap := by
    unfold w; unfold W at limit
    rw [a.row,← limit]
    simp; omega
  refine ⟨_,step,?_,show v = _ by rw [← vn]; simp,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if !v.ult w then 4400#64 else 4108#64) + (P + 32 - 4096#64) = _
  simp only [show (!v.ult w) = true ↔ ¬ n < cap by simp [BitVec.ult,vn,wc]]
  by_cases e : n < cap
  · simpa only [e,not_true_eq_false,ite_true,ite_false] using bv_reloc_off P 32 4108#64 44 rfl
  · simpa only [e,not_false_eq_true,ite_true,ite_false] using bv_reloc_off P 32 4400#64 336 rfl

theorem kindK_run (hc : CodeAt im P blockK) (hp : s.pc = P+44) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = (if s.getReg .x27 = 0 then P+56 else P+48) ∧
      RegsPreserved [] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  refine ⟨_,symRun_reloc kindK rfl (CodeAt.sub hc 11 1 (by decide)) s hp trivial,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if s.getReg .x27 == 0#64 then 4108#64 else 4100#64) + _ = _
  by_cases h : s.getReg .x27 = 0
  · simpa [h] using bv_reloc_off P 44 4108 56 rfl
  · simpa [show s.getReg .x27 ≠ 0#64 from h] using bv_reloc_off P 44 4100 48 rfl

theorem tip_jumpK (hc : CodeAt im P blockK) (hp : s.pc = P+48) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = P+VK+48 ∧ t.getReg .x7 = s.getReg .x27 ∧
      RegsPreserved [.x7] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  refine ⟨_,symRun_reloc tipJumpK rfl (CodeAt.sub hc 12 2 (by decide)) s hp trivial,?_,rfl,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc,BitVec.add_assoc]
  exact bv_reloc_off P 48 2108 (VK+48) (by decide)

theorem stub_stepK (walk : WalkK im P) (hc : CodeAt im P blockK) (hp : s.pc = P+SK+8) (hx1 : s.getReg .x1 = P+32) :
    Steps im s 1 1 (s.setPC (P+32)) := by
  have hf : fetch im s = some (.base (.JALR .x0 .x1 0)) :=
    (CodeAt.fetch_at walk.stub 2 0x00008067#32 rfl s (by rw [hp]; rfl)).trans rfl
  have hs : ordinaryStep s (.base (.JALR .x0 .x1 0)) =
      some (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,signExtend12]
  have ev : s.getReg .x1 &&& ~~~1#64 = P+32 := by
    rw [hx1]; exact even_offK hc 32 (by decide) (by decide)
  rw [ev] at hs
  exact Steps.step hf hs (Steps.refl _)

theorem stub_retK (walk : WalkK im P) (hc : CodeAt im P blockK) (hp : s.pc = P+SK+8) (hx1 : s.getReg .x1 = P+32) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = P+32 ∧ (∀ q, t.getMem q = s.getMem q) ∧ ∀ r, t.getReg r = s.getReg r :=
  ⟨_,stub_stepK walk hc hp hx1,rfl,fun _ => rfl,fun _ => rfl⟩

theorem save_headK (walk : WalkK im P) (s : MachineState) (hp : s.pc = P+VK+408)
    (eb j : Nat) (ea : eb%8 = 0) (ez : eb+24*(j+1) ≤ MEMORY_BYTES) (ptr : s.getReg .x6 = BitVec.ofNat 64 (eb+24*j)) :
    Steps im s 4 4 (saveHeadKB.res.st.toState s (saveHeadKB.res.pc.eval s + (P+VK+408-4096#64))) ∧
      (saveHeadKB.res.st.toState s (saveHeadKB.res.pc.eval s + (P+VK+408-4096#64))).pc = P+SK := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  refine ⟨symRun_reloc saveHeadKB rfl walk.save s hp (by
    simp only [Result.obligs,saveHeadKB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr]
    simp only [accessValid,rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega),?_⟩
  rw [SymState.toState_pc]
  change 864#64 + (P+VK+408-4096#64) = _
  rw [BitVec.add_assoc P VK]
  exact bv_reloc_off P (VK+408) 864 SK (by decide)

theorem save_stubK (walk : WalkK im P) (hc : CodeAt im P blockK) (s : MachineState) (hp : s.pc = P+VK+408)
    (hx1 : s.getReg .x1 = P+32)
    (eb j : Nat) (ea : eb%8 = 0) (ez : eb+24*(j+1) ≤ MEMORY_BYTES)
    (e : PEnt) (ptr : s.getReg .x6 = BitVec.ofNat 64 (eb+24*j))
    (lo : s.getReg .x13 = nodeLo0 e.v) (hi : s.getReg .x14 = nodeLo1 e.v)
    (top : nodeHiBit e.v = 0)
    (l : s.getReg .x24 = BitVec.ofNat 64 e.li) (r : s.getReg .x25 = BitVec.ofNat 64 e.ri)
    (hl : e.li < 65536) (hr : e.ri < 65536) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = P+32 ∧ RegsPreserved [.x7] s t ∧
      MemEqOutside [(eb+24*j,eb+24*(j+1))] s t ∧ EntAt t eb j e ∧
      fld 32 t eb j = 0 ∧ fld 48 t eb j = 0 := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨step1,pu⟩ := save_headK walk s hp eb j ea ez ptr
  let u := saveHeadKB.res.st.toState s (saveHeadKB.res.pc.eval s + (P+VK+408-4096#64))
  have u6 : u.getReg .x6 = BitVec.ofNat 64 (eb+24*j) := ptr
  have sc : CodeAt im (P+SK) [0x007c63b3#32,0x00733823#32] := by
    rw [← BitVec.add_zero (P+SK)]; exact CodeAt.sub walk.stub 0 2 (by decide)
  have step2 := symRun_reloc stubKB rfl sc u pu (by
    simp only [Result.obligs,stubKB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,u6]
    simp only [accessValid,rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let v := stubKB.res.st.toState u (stubKB.res.pc.eval u + (P+SK-4096#64))
  have pv : v.pc = P+SK+8 := by
    rw [BitVec.add_assoc]; exact bv_reloc_off P SK 4104 (SK+8) (by decide)
  have g1 : RegsPreserved [.x7] s u := SymState.regsPreserved rfl s _
  have g2 : RegsPreserved [.x7] u v := SymState.regsPreserved rfl u _
  obtain ⟨t,ret,pt,mt,rt⟩ := stub_retK walk hc pv ((g2 .x1 (by decide)).trans ((g1 .x1 (by decide)).trans hx1))
  have pack : (s.getReg .x24 ||| s.getReg .x25 <<< 16) =
      BitVec.ofNat 64 (2^16*e.ri+e.li) := by
    rw [l,r,BitVec.or_comm]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm,
      ← Nat.two_pow_add_eq_or_of_lt (by omega : e.li < 2^16)]
  let a := eb+24*j
  have memv (q : Word) : v.getMem q =
      if q = BitVec.ofNat 64 (a+16) then BitVec.ofNat 64 (2^16*e.ri+e.li)
      else if q = BitVec.ofNat 64 (a+8) then nodeLo1 e.v
      else if q = BitVec.ofNat 64 a then nodeLo0 e.v else s.getMem q := by
    simp only [v,u,SymState.toState_getMem,SymState.toState_getReg,stubKB.res,saveHeadKB.res,memEval,
      Addr.eval,E.eval,BinOp.eval,ptr,bv_ofNat_add (eb+24*j) 8,bv_ofNat_add (eb+24*j) 16,lo,hi,a]
    simp only [RegFile.get,E.eval,BinOp.eval,ptr,BitVec.add_zero,bv_ofNat_add (eb+24*j) 16]
    rw [show (16#64).toNat % 64 = 16 from rfl,pack]
  have mem (q : Word) : t.getMem q =
      if q = BitVec.ofNat 64 (a+16) then BitVec.ofNat 64 (2^16*e.ri+e.li)
      else if q = BitVec.ofNat 64 (a+8) then nodeLo1 e.v
      else if q = BitVec.ofNat 64 a then nodeLo0 e.v else s.getMem q := (mt q).trans (memv q)
  have ne (x y : Nat) (h : x ≠ y) (hx : x ≤ 16) (hy : y ≤ 16) :
      ¬BitVec.ofNat 64 (a+x) = BitVec.ofNat 64 (a+y) := by
    unfold a
    rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
    omega
  have last : lw t eb j = 2^16*e.ri+e.li := by
    unfold lw
    rw [mem,if_pos rfl,bv_ofNat_toNat_of_lt (by omega)]
  have g : RegsPreserved [.x7] s t := fun r h => (rt r).trans ((g1.trans g2 (by decide) (fun _ h => h)) r h)
  refine ⟨t,(step1.trans step2).trans ret,pt,g,?_,⟨⟨?_,?_,top⟩,by rw [last]; omega,hl,hr⟩,?_,?_⟩
  · intro q h
    have hh : q.toNat < eb+24*j ∨ eb+24*(j+1) ≤ q.toNat := h _ (List.mem_cons_self ..)
    rw [mem,if_neg,if_neg,if_neg] <;> rintro rfl <;> unfold a at hh <;>
      rw [bv_ofNat_toNat_of_lt (by omega)] at hh <;> omega
  · change t.getMem (BitVec.ofNat 64 (a+0)) = _
    rw [mem,if_neg (ne 0 16 (by decide) (by decide) (by decide)),
      if_neg (ne 0 8 (by decide) (by decide) (by decide)),Nat.add_zero,if_pos rfl]
  · rw [mem,if_neg (ne 8 16 (by decide) (by decide) (by decide)),if_pos rfl]
  · unfold fld; rw [last]; omega
  · unfold fld; rw [last]; omega

theorem questionK (walk : WalkK im P) (hc : CodeAt im P blockK) (hp : s.pc = P+32)
    (ctx : Context s i) (a : Slab s i eb cap true es)
    (rows : Rows d3.top s ys (.tip cap) i k x) (loc : Located 3 (.tip cap) i k x)
    (lt : es.length < cap) :
    Amt im s (tipP (htCtx 3 0 ys) k x es.length) 52 fun t e _ calls =>
      calls = 1 ∧ t.pc = P+VK+372 ∧ Ready t true es.length e ∧
      RegsPreserved askClob s t ∧ MemEqOutside askRange s t := by
  obtain ⟨v,run,pv,nonce,gv,mv⟩ := gateK hc hp a.high ctx a.count a.limit
  rw [if_pos lt] at pv
  have nz : v.getReg .x27 ≠ 0 := by
    rw [gv _ (by decide),ctx.kind]; exact tip_pointer rows
  obtain ⟨w,step,pw,gw,mw⟩ := kindK_run hc pv
  rw [if_neg nz] at pw
  obtain ⟨z,jump,pz,z7,gz,mz⟩ := tip_jumpK hc pw
  have g : RegsPreserved askClob s z :=
    (gv.trans (c := [.x6,.x7]) gw (by decide) (by decide)).trans gz (by decide) (by decide)
  have mem (p : Word) : z.getMem p = s.getMem p := (mz p).trans ((mw p).trans (mv p))
  have mz' : RowFrame d3.top s z := ⟨fun _ _ _ _ _ => mem _,fun _ _ _ => mem _⟩
  have cz := ctx.keep g (by decide) (mem _) (mem _)
  have ptr : z.getReg .x7 = z.getMem (W (stateAddr i+40)) := by
    rw [z7,gw _ (by decide),gv _ (by decide),ctx.kind,mem]
  have five : cap = 5 := loc.tip.1
  have q := query_leafH walk.hash walk.leaf z pz (mz'.rows rows) loc.tip.2 (n := es.length)
    (by omega) cz.toHere cz.buf cz.radix cz.tree ((gz _ (by decide)).trans ((gw _ (by decide)).trans nonce)) ptr
  refine Amt.steps (k1 := 6) (K := 46) ((run.trans step).trans jump) le_rfl le_rfl (q.mono le_rfl ?_)
  rintro t e _ _ _ ⟨calls,pt,ready,gt,mt⟩
  exact ⟨calls,pt,ready,g.trans gt (by decide) (by decide),fun j hj => (mt j hj).trans (mem j)⟩

theorem appendK (walk : WalkK im P) (hc : CodeAt im P blockK) (hp : s.pc = P+VK+372)
    (ctx : Context s i) (hx1 : s.getReg .x1 = P+32) (a : Slab s i eb cap tip es)
    (lt : es.length < cap) (e : PEnt) (ready : Ready s tip es.length e) :
    ∃ t, Steps im s 16 16 t ∧ t.pc = P+32 ∧
      Context t i ∧ Slab t i eb cap tip (es++[e]) ∧ fld 32 t eb es.length = 0 ∧
      RegsPreserved modified s t ∧
      extractWord32 (t.getMem (W (stateAddr i+24))) 1 =
        extractWord32 (s.getMem (W (stateAddr i+24))) 1 ∧
      MemEqOutside [(stateAddr i+24,stateAddr i+32),(eb+24*es.length,eb+24*(es.length+1))] s t := by
  have := a.small
  have := a.high
  have := a.lo
  have := a.room
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨v,run,pv,gv,ptr,_,_,cnt,sel,mv⟩ := count_run walk.count s hp (stateAddr i) eb es.length
    (by unfold stateAddr; omega) (by unfold stateAddr; omega) ctx.row a.count a.ptr (by omega)
  obtain ⟨t,step,pt,gt,mt,ent,link,zero⟩ := save_stubK walk hc v
    (by rw [pv,BitVec.add_assoc]; rfl) ((gv _ (by decide)).trans hx1) eb es.length a.align (by omega)
    (record tip es.length e) ptr ((gv _ (by decide)).trans ready.low)
    ((gv _ (by decide)).trans ready.high) ready.top ((gv _ (by decide)).trans ready.left)
    ((gv _ (by decide)).trans ready.right) ready.tags.1 ready.tags.2
  have regs : RegsPreserved modified s t := gv.trans gt (by decide) (by decide)
  have mem : MemEqOutside [(stateAddr i+24,stateAddr i+32),(eb+24*es.length,eb+24*(es.length+1))] s t := by
    intro p h
    rw [mt,mv] <;> simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at h ⊢ <;> tauto
  have same (j : Nat) (hj : j < MEMORY_BYTES) (h1 : j < stateAddr i+24 ∨ stateAddr i+32 ≤ j)
      (h2 : j < eb+24*es.length) : t.getMem (W j) = s.getMem (W j) := by
    apply mem
    unfold W; rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [h1,h2]
  have equal : t.getMem (W (stateAddr i+24)) = v.getMem (W (stateAddr i+24)) := by
    apply mt
    unfold W; rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stateAddr]
    omega
  have g : Payload s t eb es.length := by
    apply payload_of_mem
    intro j h1 h2
    exact same j (by omega) (by unfold stateAddr; omega) h2
  have data := a.data.extend (e := e) g ent zero
  refine ⟨t,run.trans step,pt,ctx.keep regs (fun _ x => x) ?_ ?_,
    ⟨a.high,a.align,a.lo,a.room,a.small,by simp; omega,?_,?_,?_,data⟩,
    by unfold fld lw; exact link,regs,by rw [equal]; exact sel,mem⟩
  · apply mem
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stateAddr]
    change (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104)
    omega
  · exact same _ (by unfold stateAddr; omega) (by omega) (by unfold stateAddr; omega)
  · unfold W at equal
    simp only [countAt,equal,List.length_append,List.length_singleton]
    exact cnt
  · rw [same _ (by unfold stateAddr; omega) (by omega) (by unfold stateAddr; omega),a.limit]
  · rw [same _ (by unfold stateAddr; omega) (by omega) (by unfold stateAddr; omega),a.ptr]

theorem tips_runK (walk : WalkK im P) (hc : CodeAt im P blockK)
    (loc : Located 3 (.tip cap) i k x) (m : Nat) (len : es.length+m = cap)
    (hp : s.pc = P+32) (ctx : Context s i) (hx1 : s.getReg .x1 = P+32) (a : Slab s i eb cap true es)
    (rows : Rows d3.top s ys (.tip cap) i k x) :
    Amt im s (tipsP (htCtx 3 0 ys) k x m es) (68*m+3) fun t F _ calls =>
      calls = m ∧ F.length = cap ∧ t.pc = P+336 ∧ Slab t i eb cap true F ∧
      clearFrom t eb es.length cap ∧ RegsPreserved modified s t ∧ MemEqOutside (changes i eb es.length cap) s t := by
  induction m generalizing s es with
  | zero =>
    obtain ⟨t,run,pt,_,gt,mt⟩ := gateK hc hp a.high ctx a.count a.limit
    rw [if_neg (by omega)] at pt
    rw [tipsP]
    exact Amt.steps (k1 := 3) (K := 0) run le_rfl le_rfl
      (Amt.pure ⟨rfl,by omega,pt,a.move (fun _ _ _ => mt _),fun _ _ _ => by omega,fun r hr => gt r
        (fun h => hr ((by decide : [Reg.x6,.x7] ⊆ modified) h)),fun j _ => mt j⟩)
  | succ m ih =>
    have lt : es.length < cap := by omega
    rw [tipsP]
    refine Amt.bind (questionK walk hc hp ctx a rows loc lt) (by omega) ?_
    rintro u e cost calls fee ⟨rfl,pu,ready,gu,mu⟩
    have same (j : Nat) (lo : 0x40000 ≤ j) (hi : j < MEMORY_BYTES) :
        u.getMem (W j) = s.getMem (W j) := by
      apply mu
      unfold W; rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hi; omega)]
      simp only [askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      omega
    have hi := a.high
    have cu := ctx.keep gu (by decide) (mu _ (by decide))
      (same _ (by unfold stateAddr; omega) (by unfold stateAddr MEMORY_BYTES; omega))
    obtain ⟨v,step,pv,cv,av,zv,gv,_,mv⟩ :=
      appendK walk hc pu cu ((gu _ (by decide)).trans hx1) (a.move same) lt e ready
    have mem : MemEqOutside (changes i eb es.length (es++[e]).length) s v := by
      intro p h
      rw [mv,mu]
      all_goals
        simp only [changes,askRange,List.length_append,List.length_singleton,List.forall_mem_cons,
          List.not_mem_nil,false_implies,implies_true,and_true] at h ⊢
        omega
    have len' : (es++[e]).length + m = cap := by simp; omega
    have tail := ih len' pv cv ((gv _ (by decide)).trans ((gu _ (by decide)).trans hx1)) av
      ((changes.rows hi a.lo mem).rows rows)
    refine Amt.mono (K := 16+(68*m+3)) ?_ (by omega) (fun _ _ _ _ _ res => res)
    refine Amt.steps (k1 := 16) step le_rfl le_rfl (tail.mono le_rfl ?_)
    rintro t F _ _ _ ⟨calls,lenF,pt,atF,zt,gt,mt⟩
    simp only [List.length_append,List.length_singleton] at zt mt
    have old : Eqr v t eb (eb+24*(es.length+1)) := by
      have := a.lo
      have := a.room
      intro j lo hi
      apply mt
      rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at *; omega)]
      simp only [changes,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true]
      omega
    exact ⟨by omega,lenF,pt,atF,clearFrom.cons zv zt old,(gu.trans gv (by decide) (by decide) :
      RegsPreserved modified s v).trans gt (by decide) (by decide),
      changes.trans (b := es.length+1) (by omega) (by omega) (by simpa using mem) mt⟩

theorem batch_tipK (walk : WalkK im P) (hc : CodeAt im P blockK) (hp : s.pc = P)
    (loc : Located 3 (.tip cap) i k x) (id : s.getReg .x8 = W i)
    (hd : d3.top.Descriptors s ys) (rows : Rows d3.top s ys (.tip cap) i k x)
    (ev : Even (.tip cap) (.tip es)) (rest : Restored d3.top s (.tip cap) i (.tip es)) :
    Amt im s (batchP (htCtx 3 0 ys) (.tip cap) k x (.tip es)) (11+68*(cap-es.length))
      fun t a _ calls =>
        calls+es.length = cap ∧ t.pc = P+336 ∧ t.getReg .x2 = s.getReg .x2 ∧
        t.getReg .x8 = W i ∧ d3.top.Descriptors t ys ∧ CompletedTip i cap t a ∧
        clearFrom t (d3.entry i) es.length cap ∧
        MemEqOutside (changes i (d3.entry i) es.length cap) s t := by
  have bounds := d3.top.bounds
  have il := rows.1
  have ih := rows.2.1
  have size := rows.2.2.1
  have slab := restore_slab hd (by omega) ih size ev rest.1 rest.2
  obtain ⟨u,go,pu,ctx,gu,mu⟩ := enterK hc hp slab.high id
  have high (j : Nat) (lo : 0x40000 ≤ j) (hi : j < MEMORY_BYTES) :
      u.getMem (W j) = s.getMem (W j) := by
    apply mu
    unfold W; rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hi; omega)]
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have ru : RowFrame d3.top s u := by
    constructor
    · intro y hy o ho _
      exact high _ (by unfold stateAddr; omega) (by unfold stateAddr MEMORY_BYTES; omega)
    · intro z lo hi
      exact high z (by omega) (by unfold MEMORY_BYTES; omega)
  have := slab.len
  have run := tips_runK walk hc loc (cap-es.length) (by omega) pu ctx.toContext ctx.link (slab.move high) (ru.rows rows)
  rw [batchP,show 11+68*(cap-es.length) = 8+(68*(cap-es.length)+3) by omega]
  refine Amt.steps (k1 := 8) go le_rfl le_rfl (Amt.bind run le_rfl ?_)
  rintro t F _ _ _ ⟨calls,len,pt,atF,zt,gt,mt⟩
  have mem : MemEqOutside (changes i (d3.entry i) es.length cap) s t := by
    intro p h
    rw [mt p h,mu]
    simp only [changes,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at h ⊢
    omega
  have valid : d3.top.Valid := Setup.plan_valid 3 0
  have room : d3.entry i+24*F.length ≤ d3.bucket 1 := by
    rw [len,← size]
    exact WalkPlan.entry_room valid (by omega) ih
  have data : ListAt d3.top false t i (F.mapIdx (record true)) := by
    refine ⟨atF.ptr,?_,atF.data.1,by simp⟩
    rw [List.length_mapIdx]
    exact room.trans (by rw [Setup.top_bounds.1]; decide)
  refine Amt.pure ⟨by omega,pt,(gt _ (by decide)).trans (gu _ (by decide)),
    (gt _ (by decide)).trans ctx.id,(changes.rows slab.high slab.lo mem).descriptors hd,
    ⟨F,by rw [len],len,atF,ih,size,by omega,room,data⟩,zt,mem⟩

theorem join_headK (hc : CodeAt im P blockK) (hp : s.pc = P+56)
    (hi : i < 412) (node : Here s i) (cur : Cursor d3 s i st q) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if q = [] then P+108 else P+64) ∧
      (t.getReg .x6).toNat = headAt s i ∧ RegsPreserved [.x6] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have c : CodeAt im (P+56) [0x0204e303#32,0x02030863#32] := CodeAt.sub hc 14 2 (by decide)
  have step := symRun_reloc joinHeadK rfl c s hp (by
    simp only [Result.obligs,joinHeadK.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,node.row,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let v := (extractWord32 (s.getMem (s.getReg .x9 + 32#64)) 0).zeroExtend 64
  have val : v.toNat = headAt s i := by
    unfold v headAt
    rw [node.row,bv_ofNat_add (stateAddr i) 32]
    simp; omega
  refine ⟨_,step,?_,val,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if v == 0#64 then 4148#64 else 4104#64) + (P+56-4096#64) = _
  have eq : v = 0#64 ↔ q = [] := by rw [← BitVec.toNat_inj,val]; exact cur.head.1
  by_cases z : v = 0#64
  · simpa [z,eq.mp z] using bv_reloc_off P 56 4148 108 rfl
  · simpa [z,mt eq.mpr z] using bv_reloc_off P 56 4104 64 rfl

theorem join_setK (hc : CodeAt im P blockK) (hp : s.pc = P+64)
    (index : s.getReg .x26 = W st) (pos : 0 < st) (small : st < 2^32)
    (hi : i < 1024) (node : Here s i)
    (sel : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i+24))) 1).toNat = st%2) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = (if st%2 = 0 then P+96 else P+104) ∧
      t.getReg .x20 = W ((st-1)/2+1) ∧ t.getReg .x7 = W (stateAddr (2*i)) ∧
      (t.getReg .x28).toNat = st%2 ∧ t.getReg .x24 = W ((st-1)/2+1) ∧ t.getReg .x25 = s.getReg .x6 ∧
      RegsPreserved [.x7,.x20,.x24,.x25,.x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have c : CodeAt im (P+64) [0x001d0a13#32,0x001a5a13#32,0x00741393#32,0x012383b3#32,
      0x01c4ee03#32,0x000a0c13#32,0x00030c93#32,0x000e1663#32] := CodeAt.sub hc 16 8 (by decide)
  have step := symRun_reloc joinSetK rfl c s hp (by
    simp only [Result.obligs,joinSetK.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,node.row,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let v := (extractWord32 (s.getMem (s.getReg .x9 + 24#64)) 1).zeroExtend 64
  have val : v.toNat = st%2 := by
    unfold v
    rw [node.row,bv_ofNat_add (stateAddr i) 24,← sel]
    simp; omega
  have idx : (s.getReg .x26+1#64) >>> 1 = W ((st-1)/2+1) := by
    rw [index]
    apply BitVec.eq_of_toNat_eq
    simp [W,Nat.shiftRight_eq_div_pow]
    omega
  refine ⟨_,step,?_,idx,?_,val,idx,rfl,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · rw [SymState.toState_pc]
    change (if v != 0#64 then 4136#64 else 4128#64) + (P+64-4096#64) = _
    have eq : v = 0#64 ↔ st%2 = 0 := by rw [← BitVec.toNat_inj,val]; rfl
    by_cases z : v = 0#64
    · simpa [z,eq.mp z] using bv_reloc_off P 64 4128 96 rfl
    · simpa [z,mt eq.mpr z] using bv_reloc_off P 64 4136 104 rfl
  · change (s.getReg .x8 <<< 7) + s.getReg .x18 = _
    rw [node.id,node.base]
    apply BitVec.eq_of_toNat_eq
    simp [stateAddr,Nat.shiftLeft_eq]; omega

theorem swap_runK (hc : CodeAt im P blockK) (hp : s.pc = P+96) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = P+104 ∧ t.getReg .x24 = s.getReg .x6 ∧
      t.getReg .x25 = s.getReg .x20 ∧ RegsPreserved [.x24,.x25] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_,symRun_reloc swapK rfl (CodeAt.sub hc 24 2 (by decide)) s hp trivial,bv_reloc_off P 96 4104 104 rfl,
    rfl,rfl,SymState.regsPreserved rfl s _,fun _ => rfl⟩

theorem ptr_jumpK (hc : CodeAt im P blockK) (hp : s.pc = P+104) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = P+(VK-940) ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_,symRun_reloc ptrJumpK rfl (CodeAt.sub hc 26 1 (by decide)) s hp trivial,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  exact bv_reloc_off P 104 1064 (VK-940) (by decide)

theorem partnersK (hc : CodeAt im P blockK) (hp : s.pc = P+64)
    (hi : i < 1024) (node : Here s i) (cur : Cursor d3 s i st (p::q))
    (head : (s.getReg .x6).toNat = headAt s i)
    (index : s.getReg .x26 = W st) (pos : 0 < st) (small : st < 2^32) :
    ∃ t n, n ≤ 11 ∧ Steps im s n n t ∧ t.pc = P+(VK-940) ∧
      t.getReg .x7 = W (stateAddr (2*i)) ∧ (t.getReg .x28).toNat = st%2 ∧
      t.getReg .x24 = W (p.1+1) ∧ t.getReg .x25 = W (p.2+1) ∧
      RegsPreserved [.x7,.x20,.x24,.x25,.x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u,ru,pu,i20,base,v,a24,a25,gu,mu⟩ := join_setK hc hp index pos small hi node (by rw [cur.1]; omega)
  obtain ⟨opp,own⟩ := cur.head.2 _ _ rfl
  have num : s.getReg .x6 = W (headAt s i) := by
    rw [← head]; simp [W]
  rcases Nat.mod_two_eq_zero_or_one st with e|e
  · rw [if_pos e] at pu
    simp only [e,Nat.zero_ne_one,ite_false] at opp own
    obtain ⟨w,rw',pw,w24,w25,gw,mw⟩ := swap_runK hc pu
    obtain ⟨z,rz,pz,gz,mz⟩ := ptr_jumpK hc pw
    refine ⟨z,11,le_rfl,(ru.trans rw').trans rz,pz,?_,?_,?_,?_,?_,
      fun a => (mz a).trans ((mw a).trans (mu a))⟩
    · rw [gz _ (by decide),gw _ (by decide)]; exact base
    · rw [gz _ (by decide),gw _ (by decide)]; exact v
    · rw [gz _ (by decide),w24,gu _ (by decide),opp]; exact num
    · rw [gz _ (by decide),w25,i20,own]
    · exact (gu.trans (c := [.x7,.x20,.x24,.x25,.x28]) gw (by decide) (by decide)).trans gz (by decide) (by decide)
  · rw [if_neg (by omega)] at pu
    simp only [e,ite_true] at opp own
    obtain ⟨z,rz,pz,gz,mz⟩ := ptr_jumpK hc pu
    refine ⟨z,9,by decide,ru.trans rz,pz,?_,?_,?_,?_,gu.trans gz (by decide) (by decide),
      fun a => (mz a).trans (mu a)⟩
    · rw [gz _ (by decide)]; exact base
    · rw [gz _ (by decide)]; exact v
    · rw [gz _ (by decide),a24,own]
    · rw [gz _ (by decide),a25,opp]; exact num

theorem take_pairK (walk : WalkK im P) (hc : CodeAt im P blockK) (hp : s.pc = P+64)
    (il : 2 ≤ i) (hi : i < 412) (node : Here s i) (cur : Cursor d3 s i st (p::q))
    (head : (s.getReg .x6).toNat = headAt s i)
    (index : s.getReg .x26 = W st) (pos : 0 < st) (small : st < 2^32)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (lt : p.1 < L.es.length ∧ p.2 < R.es.length) :
    ∃ t k, k ≤ 31 ∧ Steps im s k k t ∧ t.pc = P+VK+264 ∧
      t.getReg .x24 = W (p.1+1) ∧ t.getReg .x25 = W (p.2+1) ∧
      t.getReg .x13 = W (d3.entry (2*i)+24*p.1) ∧
      t.getReg .x14 = W (d3.entry (2*i+1)+24*p.2) ∧
      RegsPreserved [.x7,.x13,.x14,.x20,.x24,.x25,.x28,.x29,.x30,.x31] s t ∧
      MemEqOutside [(stateAddr i+32,stateAddr i+40)] s t ∧ Cursor d3 t i st q := by
  obtain ⟨u,n,hn,ru,pu,base,v,x,y,gu,mu⟩ := partnersK hc hp (by omega) node cur head index pos small
  obtain ⟨w,m,hm,rw',pw,z,w',ptr,gw,mw⟩ := Sr.C18.Pair.side walk.pair u
    (by rw [pu,walk.fixed]; rfl) (d := d3) (p := p) (by omega)
    base v x y (by rw [mu]; exact a.ptr) (by rw [mu]; exact b.ptr)
  have pw' : w.pc = P+VK+256 := by rw [pw,walk.fixed]; rfl
  have mem (r : Word) : w.getMem r = s.getMem r := (mw r).trans (mu r)
  have hw := (node.keep gu (by decide)).keep gw (by decide)
  have pop : ∃ t, Steps im w 2 2 t ∧ t.pc = P+VK+256+8 ∧ RegsPreserved [.x29] w t ∧
      MemEqOutside [(stateAddr i+32,stateAddr i+40)] w t ∧ Cursor d3 t i st q := by
    rcases Nat.mod_two_eq_zero_or_one st with e|e
    · obtain ⟨al,lo,bound,_⟩ := a.read (by omega) (by omega) lt.1
      have c := cur.same (t := w) mem
      simp only [Cursor,e,Nat.add_zero,Nat.zero_ne_one,ite_false] at c ptr ⊢
      exact pop_marked_run walk.pop w pw' _ _ _ _ (by unfold stateAddr; omega)
        (by unfold stateAddr; omega) al lo L.es bound p q c hw.row _ (by simp [show (st+1)%2 = 1-st%2 by omega,e]) lt.1 ptr
    · obtain ⟨al,lo,bound,_⟩ := b.read (by omega) (by omega) lt.2
      have c := cur.same (t := w) mem
      simp only [Cursor,e,ite_true] at c ptr ⊢
      exact pop_marked_run walk.pop w pw' _ _ _ _ (by unfold stateAddr; omega)
        (by unfold stateAddr; omega) al lo R.es bound p q c hw.row _ (by simp [show (st+1)%2 = 1-st%2 by omega,e]) lt.2 ptr
  obtain ⟨t,rt,pt,gt,mt,ct⟩ := pop
  refine ⟨t,_,by show n+m+2 ≤ 31; omega,(ru.trans rw').trans rt,
    by rw [pt,BitVec.add_assoc]; rfl,?_,?_,(gt _ (by decide)).trans z,
    (gt _ (by decide)).trans w',?_,fun a ha => (mt a ha).trans (mem a),ct⟩
  · rw [gt _ (by decide),gw _ (by decide),x]
  · rw [gt _ (by decide),gw _ (by decide),y]
  · exact (gu.trans gw (by decide) (by decide) :
      RegsPreserved [.x7,.x13,.x14,.x20,.x24,.x25,.x28,.x29,.x30,.x31] s w).trans gt
      (by decide) (by decide)

theorem query_joinK (walk : WalkK im P) (hc : CodeAt im P blockK) (hp : s.pc = P+64)
    (il : 2 ≤ i) (ctx : Context s i) (cur : Cursor d3 s i st (p::q))
    (head : (s.getReg .x6).toNat = headAt s i)
    (index : s.getReg .x26 = W st) (pos : 0 < st) (sm : st < 2^32)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (loc : Located 3 (.join m cap l r) i k x)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (lt : p.1 < L.es.length ∧ p.2 < R.es.length)
    (small : p.1 < 65535 ∧ p.2 < 65535) (j : Nat) :
    Amt im s (askP (htCtx 3 0 ys) k x L R p) 64 fun t e _ calls =>
      calls = 1 ∧ t.pc = P+VK+372 ∧ Ready t false j e ∧ ixs e = p ∧
      RegsPreserved (.x20 :: askClob) s t ∧ MemEqOutside (joinRange i) s t ∧ Cursor d3 t i st q := by
  have hi : i < 412 := rows.2.1
  obtain ⟨u,n,hn,ru,pu,ux,uy,pl,pr,gu,mu,cq⟩ :=
    take_pairK walk hc hp il hi ctx.toHere cur head index pos sm a b lt
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨ax,lx,bx,vl⟩ := a.read (by omega) (by omega) lt.1
  obtain ⟨ay,ly,by',vr⟩ := b.read (by omega) (by omega) lt.2
  have read (j : Nat) (hj : j < MEMORY_BYTES) (outside : j < stateAddr i+32 ∨ stateAddr i+40 ≤ j) :
      u.getMem (BitVec.ofNat 64 j) = s.getMem (BitVec.ofNat 64 j) :=
    Z.outN mu hj (by simpa using outside)
  have val {j : Nat} {v : Node} (lo : 0x700000 ≤ j) (up : j+16 ≤ MEMORY_BYTES) (z : Val s j v) :
      Val u j v :=
    ⟨(read _ (by omega) (by unfold stateAddr; omega)).trans z.1,
     (read _ (by omega) (by unfold stateAddr; omega)).trans z.2.1,z.2.2⟩
  have word : i ≠ 1 → u.getMem (W (stateAddr i+16)) =
      packHdr0 0 KIND_H_HT 3 x (k-1) 0 0 := by
    intro ne
    have hdr : s.getMem (W (stateAddr i+16)) = W (512+3*4096+x*65536+(k-1)*2^28) :=
      rows.2.2.2.2.2.2.1 ne
    have := loc.1
    have := loc.2.1
    unfold W at hdr ⊢
    rw [read _ (by unfold stateAddr; omega) (by omega),hdr]
    simp [packHdr0,KIND_H_HT,Nat.mod_eq_of_lt (by omega : x < 4096),
      Nat.mod_eq_of_lt (by omega : k-1 < 32)]
  have tree : u.getMem 0x1008 = 0 :=
    (read 0x1008 (by decide) (by unfold stateAddr; omega)).trans ctx.tree
  obtain ⟨v,n',hn',rv,_,gv,mv,pkt⟩ := walk.pkt u pu (by omega) (ctx.toHere.keep gu (by decide))
    ((gu _ (by decide)).trans ctx.buf) pl pr (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) tree (val (by omega) (by omega) vl)
    (val (by omega) (by omega) vr) (k := k) (j := x) word
  have ne : i ≠ 1 := by omega
  have g : RegsPreserved (.x20 :: askClob) s v := gu.trans gv (by decide) (by decide)
  have z := (pkt ne).2 ((g _ (by decide)).trans ctx.buf) ((g _ (by decide)).trans ctx.radix) (pkt ne).1
  have notTip : ¬ (k = 0 ∨ k = 1 ∧ htDeep 3 ≤ 2*x) := loc.join.2.1
  simp only [askP,htCtx,if_neg notTip,pure_bind]
  refine Amt.steps (k1 := 46) (K := 18) (ru.trans rv) (by omega) (by omega) (Amt.bind z le_rfl ?_)
  rintro t ans cost calls _ ⟨rfl,pt,lo,high,gt,mt⟩
  have valid := inMerkle_merkleNodeOf ans
  refine Amt.pure ⟨rfl,pt,⟨valid,merkle_hiBit_zero valid,lo,high,
    (gt _ (by decide)).trans ((gv _ (by decide)).trans ux),
    (gt _ (by decide)).trans ((gv _ (by decide)).trans uy),by simp [record]; omega⟩,
    rfl,g.trans gt (by decide) (by decide),?_,?_⟩
  · intro j hj
    rw [mt,mv,mu]
    all_goals
      simp only [joinRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true] at hj ⊢
      omega
  · apply Cursor.frameHash (d := d3.top) cq (Setup.plan_valid 3 0) (by omega) hi
    intro j lo up
    rw [mt,mv] <;> rw [bv_ofNat_toNat_of_lt up] <;>
      simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] <;> omega

theorem _root_.ShrincsGolfCandidate.S2769.Machine.Sr.TopE.Select.Fallback.Context.keepC {rs : List Reg} (a : Context s i) (g : RegsPreserved rs s t)
    (cl : rs ⊆ clob) (tree : t.getMem 0x1008 = s.getMem 0x1008)
    (kind : t.getMem (W (stateAddr i+40)) = s.getMem (W (stateAddr i+40))) :
    Context t i := by
  have h : RegsPreserved clob s t := fun r hr => g r (fun e => hr (cl e))
  exact ⟨a.toHere.keep h (by decide),(h _ (by decide)).trans a.buf,
    (h _ (by decide)).trans a.radix,tree.trans a.tree,
    (h _ (by decide)).trans (a.kind.trans kind.symm)⟩

theorem pending_runK (walk : WalkK im P) (hc : CodeAt im P blockK) (hp : s.pc = P+64)
    (il : 2 ≤ i) (ctx : Context s i) (hx1 : s.getReg .x1 = P+32) (cur : Cursor d3 s i st (p::q))
    (head : (s.getReg .x6).toNat = headAt s i)
    (index : s.getReg .x26 = W st) (pos : 0 < st) (sm : st < 2^32)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (loc : Located 3 (.join m cap l r) i k x)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length) (small : nl ≤ 65535 ∧ nr ≤ 65535)
    (mi : MoreI cap nl nr es st (p::q)) (lt : es.length < cap) :
    Amt im s (askP (htCtx 3 0 ys) k x L R p) 80 fun t e _ calls =>
      calls = 1 ∧ t.pc = P+32 ∧ ixs e = p ∧ Context t i ∧ Cursor d3 t i st q ∧
      MoreI cap nl nr (es++[e]) st q ∧ Slab t i (d3.entry i) cap false (es++[e]) ∧
      fld 32 t (d3.entry i) es.length = 0 ∧ RegsPreserved clob s t ∧
      MemEqOutside (update i (d3.entry i) es.length (es.length+1)) s t := by
  have hi : i < 412 := rows.2.1
  have pair := mi.rng p (List.mem_append_right _ (List.mem_cons_self ..))
  have run := query_joinK walk hc hp il ctx cur head index pos sm a b loc rows (by omega) (by omega) es.length
  rw [← bind_pure (askP _ _ _ _ _ _)]
  refine Amt.bind run (by decide) ?_
  rintro u e cost calls fee ⟨rfl,pu,ready,eq,gu,mu,cq⟩
  have cu : Context u i := by
    apply ctx.keepC gu (by decide)
    · apply mu
      simp only [joinRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stateAddr]
      change (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104)
      omega
    · apply mu
      unfold W; rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
      simp only [joinRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stateAddr]
      omega
  obtain ⟨t,step,pt,ct,atF,zt,gt,sel,mt⟩ :=
    appendK walk hc pu cu ((gu _ (by decide)).trans hx1) (moved slab mu) lt e ready
  have next := mi.ask lt eq
  have tail : Cursor d3 t i st q := by
    refine cursor_after hi il cq rows.2.2.1 a b ?_ sel lt mt
    intro z hz
    have := next.rng z (List.mem_append_right _ hz)
    omega
  refine (Amt.steps (k1 := 16) (K := 0) step le_rfl le_rfl (Amt.pure ?_)).mono
    (by omega) (fun _ _ _ _ _ res => res)
  refine ⟨rfl,pt,eq,ct,tail,next,atF,zt,gu.trans gt (by decide) (by decide),?_⟩
  intro j hj
  rw [mt,mu]
  all_goals
    simp only [update,joinRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at hj ⊢
    omega

theorem turnK (walk : WalkK im P) (hc : CodeAt im P blockK) (hp : s.pc = P+32)
    (il : 2 ≤ i) (ctx : Context s i) (hx1 : s.getReg .x1 = P+32) (cur : Cursor d3 s i st (p::q))
    (index : s.getReg .x26 = W st) (bound : st < 2^32)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (loc : Located 3 (.join m cap l r) i k x)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length) (small : nl ≤ 65535 ∧ nr ≤ 65535)
    (mi : MoreI cap nl nr es st (p::q)) (lt : es.length < cap) :
    Amt im s (askP (htCtx 3 0 ys) k x L R p) 86 fun t e _ calls =>
      calls = 1 ∧ t.pc = P+32 ∧ ixs e = p ∧ Context t i ∧ Cursor d3 t i st q ∧
      MoreI cap nl nr (es++[e]) st q ∧ Slab t i (d3.entry i) cap false (es++[e]) ∧
      fld 32 t (d3.entry i) es.length = 0 ∧ RegsPreserved clob s t ∧
      MemEqOutside (update i (d3.entry i) es.length (es.length+1)) s t := by
  have hi : i < 412 := rows.2.1
  have pos := (mi.rng p (List.mem_append_right _ (List.mem_cons_self ..))).1
  obtain ⟨v,run,pv,_,gv,mv⟩ := gateK hc hp slab.high ctx slab.count slab.limit
  rw [if_pos lt] at pv
  have zero : v.getReg .x27 = 0 := (gv _ (by decide)).trans (ctx.kind.trans rows.2.2.2.2.2.1)
  obtain ⟨w,step,pw,gw,mw⟩ := kindK_run hc pv
  rw [if_pos zero] at pw
  have mvw (p : Word) : w.getMem p = s.getMem p := (mw p).trans (mv p)
  have gvw : RegsPreserved [.x6,.x7] s w := gv.trans gw (by decide) (by decide)
  obtain ⟨u,hd,pu,head,gu,mu⟩ := join_headK hc pw hi (ctx.toHere.keep gvw (by decide)) (cur.same mvw)
  rw [if_neg (by simp)] at pu
  have mem (p : Word) : u.getMem p = s.getMem p := (mu _).trans (mvw _)
  have g : RegsPreserved modified s u := gvw.trans gu (by decide) (by decide)
  have cu : Context u i := ctx.keep g (by decide) (mem _) (mem _)
  have frame : RowFrame d3.top s u := ⟨fun _ _ _ _ _ => mem _,fun _ _ _ => mem _⟩
  have child {j : Nat} {A : PSt} (a : ChildAt s j A) : ChildAt u j A := by
    obtain ⟨ptr,high,tip,z⟩ := a
    exact ⟨by rw [mem,ptr],high,tip,z.congr (fun _ _ _ => mem _)⟩
  have num : (u.getReg .x6).toNat = headAt u i := by
    rw [head,headAt,headAt,mu,mvw]
  have pay := pending_runK walk hc pu il cu ((g _ (by decide)).trans hx1) (cur.same mem) num
    ((g _ (by decide)).trans index) (Nat.lt_of_le_of_lt (Nat.zero_le _) pos) bound (child a) (child b)
    loc (frame.rows rows) (slab.move (fun _ _ _ => mem _)) ls rs small mi lt
  refine Amt.steps (k1 := 6) (K := 80) ((run.trans step).trans hd) le_rfl le_rfl (pay.mono le_rfl ?_)
  rintro t e _ _ _ ⟨calls,pt,eq,ct,cq,next,atF,zt,gt,mt⟩
  exact ⟨calls,pt,eq,ct,cq,next,atF,zt,g.trans gt (by decide) (by decide),
    fun j hj => (mt j hj).trans (mem j)⟩

def DrainedK (P : Word) (i cap nl nr st start : Nat) (s t : MachineState) (F : List PEnt)
    (cost calls : Nat) : Prop :=
  F.length = start+calls ∧ cost ≤ 86*calls+6 ∧ Context t i ∧
  Slab t i (d3.entry i) cap false F ∧ MoreI cap nl nr F st [] ∧
  (if cap ≤ F.length then t.pc = P+336 else t.pc = P+108 ∧ Cursor d3 t i st []) ∧
  clearFrom t (d3.entry i) start F.length ∧
  RegsPreserved clob s t ∧ MemEqOutside (update i (d3.entry i) start F.length) s t

theorem doneK (hc : CodeAt im P blockK) (hp : s.pc = P+32)
    (hi : i < 412) (ctx : Context s i) (cur : Cursor d3 s i st q)
    (zero : s.getReg .x27 = 0)
    (slab : Slab s i (d3.entry i) cap false es)
    (mi : MoreI cap nl nr es st q) (stop : cap ≤ es.length ∨ q = []) :
    Amt im s (pure es) (86*(cap-es.length)+6)
      (DrainedK P i cap nl nr st es.length s) := by
  obtain ⟨v,run,pv,_,gv,mv⟩ := gateK hc hp slab.high ctx slab.count slab.limit
  have empty : MoreI cap nl nr es st [] := by
    refine ⟨mi.len,?_,?_⟩
    · rw [List.append_nil]; exact (List.nodup_append.mp mi.nodup).1
    · rw [List.append_nil]
      exact fun p h => mi.rng p (List.mem_append_left _ h)
  by_cases lt : es.length < cap
  · rw [if_pos lt] at pv
    have eq := stop.resolve_left (by omega)
    subst q
    obtain ⟨w,step,pw,gw,mw⟩ := kindK_run hc pv
    rw [if_pos ((gv _ (by decide)).trans zero)] at pw
    have mvw (p : Word) : w.getMem p = s.getMem p := (mw p).trans (mv p)
    have gvw : RegsPreserved [.x6,.x7] s w := gv.trans gw (by decide) (by decide)
    obtain ⟨t,hd,pt,_,gt,mt⟩ := join_headK hc pw hi (ctx.toHere.keep gvw (by decide)) (cur.same mvw)
    rw [if_pos rfl] at pt
    have mem (j : Word) : t.getMem j = s.getMem j := (mt _).trans (mvw _)
    have g : RegsPreserved modified s t := gvw.trans gt (by decide) (by decide)
    refine (Amt.steps (k1 := 6) (K := 0) ((run.trans step).trans hd) le_rfl le_rfl (Amt.pure ?_)).mono
      (by omega) (fun _ _ _ _ _ h => h)
    exact ⟨rfl,le_rfl,ctx.keep g (by decide) (mem _) (mem _),slab.move (fun _ _ _ => mem _),
      empty,by rw [if_neg (by omega)]; exact ⟨pt,cur.same mem⟩,
      fun _ _ _ => by omega,fun r h => g r (fun hr => h ((by decide : modified ⊆ clob) hr)),fun j _ => mem j⟩
  · rw [if_neg lt] at pv
    refine (Amt.steps (k1 := 3) (K := 0) run le_rfl le_rfl (Amt.pure ?_)).mono
      (by omega) (fun _ _ _ _ _ h => h)
    exact ⟨rfl,by decide,ctx.keep gv (by decide) (mv _) (mv _),slab.move (fun _ _ _ => mv _),
      empty,by rw [if_pos (by omega)]; exact pv,fun _ _ _ => by omega,fun r h => gv r
        (fun hr => h ((by decide : [Reg.x6,.x7] ⊆ clob) hr)),fun j _ => mv j⟩

theorem drain_runK (walk : WalkK im P) (hc : CodeAt im P blockK) (hp : s.pc = P+32)
    (il : 2 ≤ i) (ctx : Context s i) (hx1 : s.getReg .x1 = P+32) (cur : Cursor d3 s i st q)
    (index : s.getReg .x26 = W st) (bound : st < 2^32)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (loc : Located 3 (.join m cap l r) i k x)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length) (small : nl ≤ 65535 ∧ nr ≤ 65535)
    (mi : MoreI cap nl nr es st q) :
    Amt im s (drain (htCtx 3 0 ys) cap k x L R es q) (86*(cap-es.length)+6)
      (DrainedK P i cap nl nr st es.length s) := by
  have hi : i < 412 := rows.2.1
  have zero : s.getReg .x27 = 0 := ctx.kind.trans rows.2.2.2.2.2.1
  induction q generalizing s es with
  | nil => rw [drain]; exact doneK hc hp hi ctx cur zero slab mi (.inr rfl)
  | cons p q ih =>
    rw [drain]
    by_cases full : cap ≤ es.length
    · rw [if_pos full]; exact doneK hc hp hi ctx cur zero slab mi (.inl full)
    rw [if_neg full]
    have lt : es.length < cap := by omega
    refine Amt.bind (turnK walk hc hp il ctx hx1 cur index bound a b loc rows slab ls rs small mi lt)
      (by omega) ?_
    rintro u e cost calls fee ⟨rfl,pu,_,cu,cq,next,au,zu,gu,mu⟩
    have le : es.length+1 ≤ d3.capacity i := by
      have z : d3.capacity i = cap := rows.2.2.1
      omega
    have tail := ih pu cu ((gu _ (by decide)).trans hx1) cq ((gu _ (by decide)).trans index)
      (a.after mu il hi (by omega) (by omega) le) (b.after mu il hi (by omega) (by omega) le)
      ((update.rows hi slab.lo mu).rows rows) au next
      (cu.kind.trans ((update.rows hi slab.lo mu).rows rows).2.2.2.2.2.1)
    refine tail.mono (by simp only [List.length_append,List.length_singleton]; omega) ?_
    rintro t F c h _ ⟨len,price,ct,atF,inv,exit,zt,gt,mt⟩
    simp only [List.length_append,List.length_singleton] at len zt mt
    have old : Eqr u t (d3.entry i) (d3.entry i+24*(es.length+1)) := by
      have := slab.lo
      have := slab.room
      intro j lo hi'
      apply mt
      rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at *; omega)]
      simp only [update,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true]
      omega
    refine ⟨by omega,by omega,ct,atF,inv,exit,clearFrom.cons zu zt old,gu.trans gt (by decide) (by decide),?_⟩
    intro j hj
    rw [mt,mu]
    all_goals
      simp only [update,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true] at hj ⊢
      omega

shrincs_block halfK := symRun {} [0x0f5d7263#32] 0x1000#64 1

theorem at_endK (link : CodeAt im (P+108) [0x0f5d7263#32]) (hp : s.pc = P+108)
    (num : s.getReg .x26 = W st) (total : s.getReg .x21 = W n)
    (small : st < 2^32) (bound : n < 2^32) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = (if st < n then P+112 else P+336) ∧
      RegsPreserved [] s t ∧ ∀ j, t.getMem j = s.getMem j := by
  refine ⟨_,symRun_reloc halfK rfl link s hp trivial,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if !(s.getReg .x26).ult (s.getReg .x21) then 4324#64 else 4100#64) +
    (P+108-4096#64) = _
  have lt : (!(s.getReg .x26).ult (s.getReg .x21)) = true ↔ ¬ st < n := by
    unfold W at num total
    simp [num,total,BitVec.ult]; omega
  simp only [lt]
  by_cases e : st < n
  · simpa only [e,not_true_eq_false,ite_true,ite_false] using bv_reloc_off P 108 4100#64 112 rfl
  · simpa only [e,not_false_eq_true,ite_true,ite_false] using bv_reloc_off P 108 4324#64 336 rfl

def ownerHoleC : List (BitVec 32) := [
  0x5302b303#32,0x5002b383#32,0x5082be03#32,0x5102be83#32,0x5382bf03#32,0x00c39f93#32,
  0x01c31513#32,0x00af8fb3#32,0x300f8b93#32,0x000e3503#32,0x00331593#32,0x00b55533#32,
  0x0ff57d13#32,0x00001637#32,0x00c585b3#32,0x2405bd83#32,0x007e4683#32,0x006686b3#32,
  0x00569693#32,0x00002737#32,0x00e68cb3#32,0x406f07b3#32,0x00fed7b3#32,0x0017cc13#32,
  0x00200a13#32,0x006a1a33#32,0x00000b13#32,0x00000993#32,0xce9fe06f#32]

def advanceCodeK := chooseCode ++ loadNextCode ++ [0x55c00eef#32,0xc85ffeef#32,0xf59ff06f#32] ++
  ownerHoleC ++ stateCode ++ [0xed5ff06f#32]

theorem advance_lengthK : advanceCodeK.length = 56 := rfl

shrincs_block backSkipK := symRun {} [0xed5ff06f#32] 0x1000#64 1

def AdvanceQ (im : Image) (pc : Word) (aux : MachineState → Nat → Prop)
    (ys : List (List Node)) (i k x m cap : Nat) (l r : Tr) (L R : PSt) (nl nr : Nat) : Prop :=
  ∀ {s : MachineState} {es : List PEnt} {st : Nat}, s.pc = pc+480 →
    Prefix aux i cap nl nr s es st → Cursor d3 s i st [] →
    ChildAt s (2*i) L → ChildAt s (2*i+1) R → Rows d3.top s ys (.join m cap l r) i k x →
    es.length < cap → st < nl+nr →
    ∃ t steps cycles, Steps im s steps cycles t ∧ steps ≤ cycles ∧ cycles ≤ 160 ∧
      t.pc = pc+400 ∧ t.getReg .x1 = s.getReg .x1 ∧ Context t i ∧ Slab t i (d3.entry i) cap false es ∧
      Cursor d3 t i (st+1) (newP m (L.es.take nl) (R.es.take nr) st) ∧
      t.getReg .x26 = W (st+1) ∧ t.getReg .x21 = W (nl+nr) ∧ aux t (st+1) ∧
      ChildAt t (2*i) L ∧ ChildAt t (2*i+1) R ∧ Rows d3.top t ys (.join m cap l r) i k x

structure NextK (pc : Word) (i m : Nat) (L R : PSt) (nl nr st : Nat)
    (s t : MachineState) : Prop where
  exit : t.pc = pc+400
  regs : RegsPreserved advanceRegs s t
  idx : t.getReg .x26 = W (st+1)
  edit : Edited s t i m L R nl nr
  front : Front i m L R nl nr t (st+1)
  cursor : Cursor d3 t i (st+1) (newP m (L.es.take nl) (R.es.take nr) st)

theorem chooseK (hc : CodeAt im (pc+480) advanceCodeK) (hp : s.pc = pc+480)
    (num : s.getReg .x26 = W st) (ls : s.getReg .x3 = W nl) (rs : s.getReg .x4 = W nr)
    (small : nl ≤ 65535 ∧ nr ≤ 65535) (lt : st < nl+nr) :
    ∃ t n, n ≤ 8 ∧ Steps im s n n t ∧
      t.pc = (if st/2 < (if st%2 = 0 then nl else nr) then pc+512 else pc+688) ∧
      t.getReg .x17 = W (st%2) ∧ t.getReg .x15 = W (st/2) ∧ t.getReg .x26 = W (st+1) ∧
      t.getReg .x7 = 0 ∧ RegsPreserved nextRegs s t ∧ ∀ z, t.getMem z = s.getMem z := by
  have c : CodeAt im (pc+480) (chooseCode.take 6) := by
    rw [← BitVec.add_zero (pc+480)]; exact CodeAt.sub hc 0 6 (by decide)
  have run := symRun_reloc chooseBlock rfl c s hp trivial
  let v := chooseBlock.res.st.toState s (chooseBlock.res.pc.eval s + (pc+480-4096#64))
  have gv : RegsPreserved nextRegs s v := SymState.regsPreserved rfl s _
  have par : (s.getReg .x26 &&& 1#64) = W (st%2) := by
    rw [num,show 1#64 = W (2^1-1) by rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [W,BitVec.toNat_and,BitVec.toNat_ofNat]
    norm_num
    omega
  have index : v.getReg .x15 = W (st/2) := by
    change s.getReg .x26 >>> 1 = _
    apply BitVec.eq_of_toNat_eq
    simp [num,W,Nat.shiftRight_eq_div_pow]; omega
  have step : v.getReg .x26 = W (st+1) := by
    change s.getReg .x26 + 1#64 = _
    unfold W at num ⊢
    rw [num,bv_ofNat_add st 1]
  have z : W (st%2) = 0#64 ↔ st%2 = 0 := by
    rw [← BitVec.toNat_inj]; simp [W]; omega
  have pv : v.pc = if st%2 = 0 then pc+508 else pc+504 := by
    change (if (s.getReg .x26 &&& 1#64) == 0#64 then 4124#64 else 4120#64) +
      (pc+480-4096#64) = _
    by_cases h : st%2 = 0
    · simpa [par,z,h] using bv_reloc_off pc 480 4124 508 rfl
    · simpa [par,z,h] using bv_reloc_off pc 480 4120 504 rfl
  let len := if st%2 = 0 then nl else nr
  have pick : ∃ u k, k ≤ 7 ∧ Steps im s k k u ∧ u.pc = pc+508 ∧
      u.getReg .x6 = W len ∧ u.getReg .x17 = W (st%2) ∧ u.getReg .x15 = W (st/2) ∧
      u.getReg .x26 = W (st+1) ∧ u.getReg .x7 = 0 ∧ RegsPreserved nextRegs s u ∧
      ∀ p, u.getMem p = s.getMem p := by
    by_cases h : st%2 = 0
    · rw [if_pos h] at pv
      exact ⟨v,6,by decide,run,pv,by unfold len; rw [if_pos h]; exact ls,par,index,step,rfl,gv,fun _ => rfl⟩
    rw [if_neg h] at pv
    have link : CodeAt im (pc+504) [0x00020313#32] := by
      have a := CodeAt.sub hc 6 1 (by decide)
      rw [BitVec.add_assoc] at a; exact a
    have r := symRun_reloc otherBlock rfl link v pv trivial
    have g := SymState.regsPreserved (st := otherBlock.res.st) (clob := [.x6]) rfl v
      (otherBlock.res.pc.eval v + (pc+504-4096#64))
    exact ⟨_,7,le_rfl,run.trans r,bv_reloc_off pc 504 4100 508 rfl,
      by unfold len; rw [if_neg h]; exact rs,par,index,step,rfl,gv.trans g (by decide) (by decide),fun _ => rfl⟩
  obtain ⟨u,k,hk,r,pu,size,side,ix,nxt,zero,g,mem⟩ := pick
  have link : CodeAt im (pc+508) [0x0a67fa63#32] := by
    have a := CodeAt.sub hc 7 1 (by decide)
    rw [BitVec.add_assoc] at a; exact a
  refine ⟨_,k+1,by omega,r.trans (symRun_reloc pastBlock rfl link u pu trivial),?_,side,ix,nxt,zero,g.trans (SymState.regsPreserved (clob := []) rfl u _) (by decide) (by decide),fun z => mem z⟩
  rw [SymState.toState_pc]
  change (if !(u.getReg .x15).ult (u.getReg .x6) then 4276#64 else 4100#64) +
    (pc+508-4096#64) = (if st/2 < len then _ else _)
  have test : (!(u.getReg .x15).ult (u.getReg .x6)) = true ↔ ¬ st/2 < len := by
    have hl : len ≤ 65535 := by unfold len; split <;> omega
    simp [ix,size,W,BitVec.ult]; omega
  simp only [test]
  by_cases e : st/2 < len
  · simpa only [e,not_true_eq_false,ite_true,ite_false] using bv_reloc_off pc 508 4100#64 512 rfl
  · simpa only [e,not_false_eq_true,ite_true,ite_false] using bv_reloc_off pc 508 4276#64 688 rfl

theorem value_nextK (hc : CodeAt im (pc+480) advanceCodeK) (pu : s.pc = pc+532)
    {v : Node} (base : s.getReg .x16 = W eb) (ix : s.getReg .x15 = W j)
    (ea : eb%8 = 0) (room : eb+24*(j+1) ≤ MEMORY_BYTES) (val : Val s (eb+24*j) v) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = pc+560 ∧ t.getReg .x16 = W eb ∧
      t.getReg .x15 = W (j+1) ∧ t.getReg .x13 = nodeLo0 v ∧ t.getReg .x14 = nodeLo1 v ∧
      RegsPreserved [.x6,.x13,.x14,.x15] s t ∧ ∀ z, t.getMem z = s.getMem z := by
  have cp : CodeAt im (pc+532) (loadNextCode.drop 5) := by
    have a := CodeAt.sub hc 13 7 (by decide)
    rw [BitVec.add_assoc] at a; exact a
  have loc : s.getReg .x16 + (((s.getReg .x15 <<< 1) + s.getReg .x15) <<< 3) =
      W (eb+24*j) := by rw [base,ix]; unfold W; rw [t24,bv_ofNat_add]
  have hm : MEMORY_BYTES = 2^24 := rfl
  have load := symRun_reloc nextValue rfl cp s pu (by
    simp only [Result.obligs,nextValue.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      show (1#64).toNat % 64 = 1 by rfl,show (3#64).toNat % 64 = 3 by rfl,loc]
    simp only [W,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let t := nextValue.res.st.toState s (nextValue.res.pc.eval s + (pc+532-4096#64))
  have gt : RegsPreserved [.x6,.x13,.x14,.x15] s t := SymState.regsPreserved rfl s _
  refine ⟨t,load,bv_reloc_off pc 532 4124 560 rfl,base,?_,?_,?_,
    gt,fun _ => rfl⟩
  · change s.getReg .x15 + 1#64 = _
    rw [ix]; unfold W; rw [bv_ofNat_add j 1]
  · change s.getMem (s.getReg .x16 + (((s.getReg .x15 <<< 1) + s.getReg .x15) <<< 3)) = _
    rw [loc]; exact val.1
  · change s.getMem (s.getReg .x16 + (((s.getReg .x15 <<< 1) + s.getReg .x15) <<< 3) + 8#64) = _
    rw [loc]; unfold W; rw [bv_ofNat_add _ 8]; exact val.2.1

theorem read_baseK (hc : CodeAt im (pc+480) advanceCodeK) (hp : s.pc = pc+528)
    (hi : j < 824) (reg : s.getReg .x6 = W (stateAddr j))
    (ptr : (extractWord32 (s.getMem (W (stateAddr j+8))) 0).toNat = eb) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc+532 ∧ t.getReg .x16 = W eb ∧
      RegsPreserved [.x16] s t ∧ ∀ z, t.getMem z = s.getMem z := by
  have c : CodeAt im (pc+528) [0x00836803#32] := by
    have a := CodeAt.sub hc 12 1 (by decide)
    rw [BitVec.add_assoc] at a; exact a
  refine ⟨_,symRun_reloc nextRead rfl c s hp (by
    simp only [Result.obligs,nextRead.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,reg,W,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega),bv_reloc_off pc 528 4100 532 rfl,?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  change (extractWord32 (s.getMem (s.getReg .x6 + 8#64)) 0).zeroExtend 64 = _
  rw [reg]; unfold W; rw [bv_ofNat_add (stateAddr j) 8,← ptr]
  apply BitVec.eq_of_toNat_eq
  simp [W]

theorem load_baseK (hc : CodeAt im (pc+480) advanceCodeK) (hp : s.pc = pc+512)
    {side : Nat} (hi : i < 412) (hs : side < 2)
    (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (par : s.getReg .x17 = W side)
    (ptr : (extractWord32 (s.getMem (W (stateAddr (2*i+side)+8))) 0).toNat = eb) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = pc+532 ∧ t.getReg .x16 = W eb ∧
      RegsPreserved [.x6,.x7,.x16] s t ∧ ∀ z, t.getMem z = s.getMem z := by
  have c : CodeAt im (pc+512) (loadNextCode.take 4) := by
    have a := CodeAt.sub hc 8 4 (by decide)
    rw [BitVec.add_assoc] at a; exact a
  have addr : ((s.getReg .x8 <<< 7) + s.getReg .x18) + (s.getReg .x17 <<< 6) =
      W (stateAddr (2*i+side)) := by
    have high : W i <<< 7 = W (128*i) := by
      apply BitVec.eq_of_toNat_eq
      simp only [W,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]; omega
    have low : W side <<< 6 = W (64*side) := by
      apply BitVec.eq_of_toNat_eq
      simp only [W,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]; omega
    rw [id,tbl,par,high,low]
    unfold W
    rw [show (0x40000 : Word) = 0x40000#64 by rfl,bv_ofNat_add (128*i) 0x40000,bv_ofNat_add]
    congr 1; unfold stateAddr; omega
  have step := symRun_reloc nextBase rfl c s hp trivial
  let u := nextBase.res.st.toState s (nextBase.res.pc.eval s + (pc+512-4096#64))
  have g : RegsPreserved [.x6,.x7] s u := SymState.regsPreserved rfl s _
  have pu : u.pc = pc+528 := bv_reloc_off pc 512 4112 528 rfl
  have h : u.getReg .x6 = W (stateAddr (2*i+side)) := addr
  obtain ⟨t,r,pt,base,gt,mt⟩ := read_baseK hc pu (by omega : 2*i+side < 824) h (eb := eb) ptr
  exact ⟨t,step.trans r,pt,base,g.trans gt (by decide) (by decide),fun z => mt z⟩

theorem load_nextK (hc : CodeAt im (pc+480) advanceCodeK) (hp : s.pc = pc+512)
    {side : Nat} {v : Node} (hi : i < 412) (hs : side < 2)
    (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (par : s.getReg .x17 = W side) (idx : s.getReg .x15 = W j)
    (ptr : (extractWord32 (s.getMem (W (stateAddr (2*i+side)+8))) 0).toNat = eb)
    (ea : eb%8 = 0) (room : eb+24*(j+1) ≤ MEMORY_BYTES) (val : Val s (eb+24*j) v) :
    ∃ t, Steps im s 12 12 t ∧ t.pc = pc+560 ∧ t.getReg .x16 = W eb ∧
      t.getReg .x15 = W (j+1) ∧ t.getReg .x13 = nodeLo0 v ∧ t.getReg .x14 = nodeLo1 v ∧
      RegsPreserved [.x6,.x7,.x13,.x14,.x15,.x16] s t ∧ ∀ z, t.getMem z = s.getMem z := by
  obtain ⟨u,step,pu,base,g,mem⟩ := load_baseK hc hp hi hs id tbl par ptr
  have vu : Val u (eb+24*j) v := by unfold Val; rw [mem,mem]; exact val
  obtain ⟨t,r,pt,b,idx',lo,high,gt,mt⟩ := value_nextK hc pu base ((g _ (by decide)).trans idx) ea room vu
  exact ⟨t,step.trans r,pt,b,idx',lo,high,g.trans gt (by decide) (by decide),fun z => (mt z).trans (mem z)⟩

theorem backK (hc : CodeAt im (pc+480) advanceCodeK) (hp : s.pc = pc+700) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc+400 ∧ RegsPreserved [] s t ∧
      ∀ p, t.getMem p = s.getMem p := by
  have c : CodeAt im (pc+700) [0xed5ff06f#32] := by
    have a := CodeAt.sub hc 55 1 (by decide)
    rw [BitVec.add_assoc] at a; exact a
  exact ⟨_,symRun_reloc backSkipK rfl c s hp trivial,bv_reloc_off pc 700 3796 400 rfl,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩

theorem read_nextK (hc : CodeAt im (pc+480) advanceCodeK)
    (hidx : CodeAt im (pc+1932) indexSubCode) (hpub : CodeAt im (pc-328) pubSubCode)
    (hp : u.pc = pc+512)
    (il : 2 ≤ i) (hi : i < 412) (md : d3.modulus i = m) (row : Packed.RowAt s (stateAddr i) m (d3.bucket i))
    (ctx : Context s i) (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (sep : d3.entry (2*i)+24*L.es.length ≤ d3.entry (2*i+1))
    (wl : Wf l L) (wr : Wf r R) (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length)
    (small : nl ≤ 65535 ∧ nr ≤ 65535) (f : Front i m L R nl nr s st)
    (he : st/2 < if st%2 = 0 then nl else nr)
    (par : u.getReg .x17 = W (st%2)) (idx : u.getReg .x15 = W (st/2))
    (nxt : u.getReg .x26 = W (st+1)) (gu : RegsPreserved nextRegs s u)
    (mu : ∀ z, u.getMem z = s.getMem z) :
    ∃ t n c, Steps im u n c t ∧ n ≤ c ∧ c ≤ 60 ∧ NextK pc i m L R nl nr st s t := by
  have v : d3.Valid := Setup.plan_valid 3 0
  obtain ⟨ba,hm,hu,_⟩ := v.2 i (by omega) hi
  change d3.bucket i%8 = 0 at ba
  change 0 < d3.modulus i at hm
  change d3.modulus i ≤ 2^20 at hu
  rw [md] at hm hu
  have ⟨bd,hiB⟩ := Plan.bucket_room v (by omega) hi
  rw [md] at hiB
  have lo : 0x700000 ≤ d3.entry (2*i) := (v.1 _ (by omega) (by change 2*i < 824; omega)).2.1
  have hlo (side : Nat) (hs : side < 2) : 0x700000 ≤ d3.entry (2*i+side) :=
    (v.1 _ (by omega) (by change 2*i+side < 824; omega)).2.1
  obtain ⟨ptr,al,room,val,hv⟩ := next_input il hi a b wl wr ls rs he
  have ptr' := ptr
  rw [← mu] at ptr'
  have val' := val
  unfold Val at val'
  rw [← mu,← mu] at val'
  obtain ⟨w,load,pw,base,index,low,high,gw,mw⟩ := load_nextK hc hp hi (by omega : st%2 < 2)
    ((gu _ (by decide)).trans ctx.id) ((gu _ (by decide)).trans ctx.base) par idx ptr' al room val'
  have mem (z : Word) := (mw z).trans (mu z)
  have row' : Packed.RowAt w (stateAddr i) m (d3.bucket i) :=
    ⟨row.align,row.bound,by rw [mem,row.modulus],by rw [mem,row.buckets],by rw [mem,row.radix]⟩
  obtain ⟨zero,own,opp⟩ := f.choose he
  have zero' : fld 32 w (d3.entry (2*i+st%2)) (st/2) = 0 := by
    unfold fld lw at zero ⊢; rw [mem,zero]
  have bounds :
      d3.entry (2*i+st%2)+24*(st/2+1) ≤ d3.bucket i ∧
      d3.entry (2*i+(1-st%2))+24*(if st%2 = 0 then nr else nl) ≤ d3.bucket i ∧
      (d3.entry (2*i+st%2)+24*(st/2+1) ≤ d3.entry (2*i+(1-st%2)) ∨
       d3.entry (2*i+(1-st%2))+24*(if st%2 = 0 then nr else nl) ≤ d3.entry (2*i+st%2)) := by
    have := b.high
    rcases Nat.mod_two_eq_zero_or_one st with h|h <;> simp [h] at he ⊢ <;> omega
  have link : CodeAt im (pc+560) [0x55c00eef#32,0xc85ffeef#32,0xf59ff06f#32] := by
    have z := CodeAt.sub hc 20 3 (by decide)
    rw [BitVec.add_assoc] at z; exact z
  have sm : st/2 < 65535 := by split at he <;> omega
  obtain ⟨t,k,hk,run,pt,gz,mz,q1,q2,side,count,data,chain⟩ :=
    read_publish_split link (dst := pc+400) (o1 := 1372#21) (o2 := 2096260#21) (o3 := 2096984#21)
      rfl (by change (pc+560)+1372#64 = pc+1932; rw [BitVec.add_assoc]; rfl)
      rfl (by change ((pc+560)+4)+(-892#64) = pc-328; rw [BitVec.add_assoc,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
      rfl (by change ((pc+560)+8)+(-168#64) = pc+400; rw [BitVec.add_assoc,BitVec.add_assoc]; rfl)
      hidx hpub w pw _ m _ _ _ hm hu ba
      (by unfold MEMORY_BYTES; omega) al (hlo _ (by omega : st%2 < 2)) (hlo _ (by omega : 1-st%2 < 2)) row'
      ((gw _ (by decide)).trans ((gu _ (by decide)).trans ctx.row)) L.es R.es st nl nr ls rs he
      ((gw _ (by decide)).trans par) base index sm zero' bounds.1 bounds.2.1 bounds.2.2
      (own.same mem) (opp.same mem) (Or.inl hv) low high
  have cq : Cursor d3 t i (st+1) (newP m (L.es.take nl) (R.es.take nr) st) :=
    pending_cursor ⟨side.trans (by omega),chain⟩
  have patch := (payload_of_mem (s := s) (t := w) (fun _ _ _ => mem _)).trans data
  have cnt : countAt t (stateAddr i) = countAt s (stateAddr i) := by
    unfold countAt; rw [count,mem]
  let p := Packed.slot (d3.bucket i) (((if st%2 = 0 then L.es else R.es).getD (st/2) default).v.toNat % m) (st%2)
  have slot : d3.bucket i ≤ p-p%8 ∧ p-p%8+8 ≤ d3.bucket i+8*m := by
    have := Nat.mod_lt ((if st%2 = 0 then L.es else R.es).getD (st/2) default).v.toNat hm
    change d3.bucket i%8 = 0 at ba
    unfold p Packed.slot; omega
  have ⟨edit,zl,zr⟩ := published hi il a b sep ls rs bd slot he f
    (fun x hx => (mz x hx).trans (mem x)) cnt patch
  have reg : RegsPreserved advanceRegs s t :=
    (gu.trans (c := advanceRegs) gw (by decide) (by decide)).trans gz (by decide) (by decide)
  refine ⟨t,_,_,load.trans run,by omega,by omega,pt,reg,?_,edit,
    Front.after_read he q1 q2 zl zr,cq⟩
  rw [gz _ (by decide),gw _ (by decide),nxt]

theorem skip_nextK (hc : CodeAt im (pc+480) advanceCodeK) (hp : u.pc = pc+688)
    (il : 2 ≤ i) (hi : i < 412) (md : d3.modulus i = m) (ctx : Context s i)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length)
    (f : Front i m L R nl nr s st)
    (he : ¬st/2 < if st%2 = 0 then nl else nr)
    (par : u.getReg .x17 = W (st%2)) (zero : u.getReg .x7 = 0)
    (nxt : u.getReg .x26 = W (st+1)) (gu : RegsPreserved nextRegs s u)
    (mu : ∀ z, u.getMem z = s.getMem z) :
    ∃ t, Steps im u 4 4 t ∧ NextK pc i m L R nl nr st s t := by
  have link : CodeAt im (pc+688) stateCode := by
    have z := CodeAt.sub hc 52 3 (by decide)
    rw [BitVec.add_assoc] at z; exact z
  obtain ⟨v,run,pv,head,side,count,gv,mv⟩ :=
    state_run link u hp (stateAddr i) (st%2) (by unfold stateAddr; omega)
      (by unfold stateAddr; omega) (by omega) ((gu _ (by decide)).trans ctx.row) par
      (by rw [zero]; decide)
  obtain ⟨t,jump,pt,gt,mt⟩ := backK hc (by rw [pv,BitVec.add_assoc]; rfl)
  have valid : d3.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry (2*i) := (valid.1 _ (by omega) (by change 2*i < 824; omega)).2.1
  have lo' : 0x700000 ≤ d3.entry (2*i+1) := (valid.1 _ (by omega) (by change 2*i+1 < 824; omega)).2.1
  have same (z : Word) (hz : 0x700000 ≤ z.toNat) : t.getMem z = s.getMem z :=
    (mt z).trans ((mv z (by simp [stateAddr]; omega)).trans (mu z))
  have pay {eb n : Nat} (el : 0x700000 ≤ eb) (room : eb+24*n ≤ d3.bucket 1) : Payload s t eb n := by
    rw [Setup.top_bounds.1] at room
    apply payload_of_mem
    intro z zl zh
    exact same _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have edit : Edited s t i m L R nl nr :=
    ⟨fun z hz => (mt z).trans ((mv z (by
        simp only [linksArea,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at hz ⊢
        exact hz.1)).trans (mu z)),
     by unfold countAt; rw [mt,count,mu],pay lo a.high,pay lo' b.high⟩
  have ff := f.move il hi md (by have := a.high; omega) (by have := b.high; omega)
    (t := t) (fun z hz _ => same z (by omega))
  have lens : leftN (st+1) nl = leftN st nl ∧ rightN (st+1) nr = rightN st nr := by
    unfold leftN rightN; split at he <;> omega
  have next : Front i m L R nl nr t (st+1) := by
    exact ⟨lens.1.symm ▸ ff.left,lens.2.symm ▸ ff.right,lens.1.symm ▸ ff.zl,lens.2.symm ▸ ff.zr⟩
  have reg : RegsPreserved advanceRegs s t :=
    (gu.trans (c := advanceRegs) gv (by decide) (by decide)).trans gt (by decide) (by decide)
  refine ⟨t,run.trans jump,pt,reg,(gt _ (by decide)).trans ((gv _ (by decide)).trans nxt),edit,next,?_⟩
  rw [newP_skip he]
  exact pending_cursor ⟨by rw [mt,side],[],by rw [mt,head,zero]; rfl,trivial,rfl⟩

theorem next_runK (hc : CodeAt im (pc+480) advanceCodeK)
    (hidx : CodeAt im (pc+1932) indexSubCode) (hpub : CodeAt im (pc-328) pubSubCode)
    (hp : s.pc = pc+480)
    (il : 2 ≤ i) (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (ctx : Context s i) (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (sep : d3.entry (2*i)+24*L.es.length ≤ d3.entry (2*i+1))
    (wl : Wf l L) (wr : Wf r R) (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length)
    (small : nl ≤ 65535 ∧ nr ≤ 65535) (f : Front i m L R nl nr s st)
    (num : s.getReg .x26 = W st) (left : s.getReg .x3 = W nl) (right : s.getReg .x4 = W nr)
    (lt : st < nl+nr) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧ c ≤ 68 ∧ NextK pc i m L R nl nr st s t := by
  have hi : i < 412 := rows.2.1
  have md : d3.modulus i = m := rows.2.2.2.1
  obtain ⟨u,n,bill,run,pu,par,idx,nxt,zero,gu,mu⟩ := chooseK hc hp num left right small lt
  by_cases he : st/2 < if st%2 = 0 then nl else nr
  · rw [if_pos he] at pu
    obtain ⟨t,j,c,r,hj,hc',done⟩ :=
      read_nextK hc hidx hpub pu il hi md rows.2.2.2.2.1 ctx a b sep wl wr ls rs small f he par idx nxt gu mu
    exact ⟨t,_,_,run.trans r,by omega,by omega,done⟩
  · rw [if_neg he] at pu
    obtain ⟨t,r,done⟩ := skip_nextK hc pu il hi md ctx a b ls rs f he par zero nxt gu mu
    exact ⟨t,_,_,run.trans r,le_rfl,by omega,done⟩

theorem advanceK (hc : CodeAt im (pc+480) advanceCodeK)
    (hidx : CodeAt im (pc+1932) indexSubCode) (hpub : CodeAt im (pc-328) pubSubCode)
    (il : 2 ≤ i) (sep : d3.entry (2*i)+24*L.es.length ≤ d3.entry (2*i+1))
    (wl : Wf l L) (wr : Wf r R) (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length)
    (small : nl ≤ 65535 ∧ nr ≤ 65535) :
    AdvanceQ im pc (Progress orig i m cap start L R nl nr) ys i k x m cap l r L R nl nr := by
  intro s es st hp pref _ a b rows _ lt
  have hi : i < 412 := rows.2.1
  have size : d3.capacity i = cap := rows.2.2.1
  have keep := pref.keep
  obtain ⟨t,n,c,run,nc,bill,post⟩ := next_runK hc hidx hpub hp il rows pref.ctx a b sep wl wr ls rs small
    keep.front pref.num keep.left keep.right lt
  have h := post.edit
  have frame := h.rows il hi
  have g := post.regs
  have valid : d3.Valid := Setup.plan_valid 3 0
  have bound (j : Nat) (ij : i < j) (jh : j < 824) :
      d3.entry i+24*cap ≤ d3.entry j := by
    rw [← size]; exact WalkPlan.slab_before (d := d3.top) valid il ij jh
  have low := bound (2*i) (by omega) (by omega)
  have low' := bound (2*i+1) (by omega) (by omega)
  have lo := pref.slab.lo
  have bd := (Plan.bucket_room valid (by omega) hi).1
  have room : d3.entry i+24*cap ≤ d3.bucket 1 := by
    rw [← size]; exact Plan.entry_room valid il (by omega)
  have tree : t.getMem 0x1008 = s.getMem 0x1008 := by
    apply h.mem
    simp only [linksArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    change (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104)
    omega
  have ct : Context t i :=
    ⟨⟨(g _ (by decide)).trans pref.ctx.id,(g _ (by decide)).trans pref.ctx.row,
      (g _ (by decide)).trans pref.ctx.base⟩,(g _ (by decide)).trans pref.ctx.buf,
      (g _ (by decide)).trans pref.ctx.radix,tree.trans pref.ctx.tree,
      (g _ (by decide)).trans (pref.ctx.kind.trans (frame.row i (by change i < 824; omega)
        40 (by decide) (by decide)).symm)⟩
  have slab := pref.slab
  have ih : i < 824 := by omega
  have atF : Slab t i (d3.entry i) cap false es := by
    refine ⟨slab.high,slab.align,slab.lo,slab.room,slab.small,slab.len,h.count.trans slab.count,
      ?_,?_,slab.data.move ?_⟩
    · have eq := frame.row i ih 0 (by decide) (by decide)
      rw [Nat.add_zero] at eq
      rw [W,eq]; exact slab.limit
    · rw [W,frame.row i ih 8 (by decide) (by decide)]; exact slab.ptr
    · intro z zl zh
      have := slab.len
      rw [List.length_mapIdx] at zh
      apply h.mem
      rw [bv_ofNat_toNat_of_lt (by have := slab.room; unfold MEMORY_BYTES at this; omega)]
      simp only [linksArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      omega
  refine ⟨t,n,c,run,nc,by omega,post.exit,g _ (by decide),ct,atF,post.cursor,post.idx,(g _ (by decide)).trans pref.total,
    ⟨(g _ (by decide)).trans keep.left,(g _ (by decide)).trans keep.right,post.front,?_,
      keep.regs.trans g (by decide) (by decide),keep.ldata.trans h.left,keep.rdata.trans h.right,?_⟩,
    a.edit (by omega) frame h.left,b.edit (by omega) frame h.right,frame.rows rows⟩
  · intro z hz
    exact (h.mem z (fun p hp => hz p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))).trans
      (keep.mem z hz)
  · rw [h.count]
    apply keep.fresh.move
    rw [slab.count]
    intro z zl zh
    have := slab.len
    apply h.mem
    rw [bv_ofNat_toNat_of_lt (by have := slab.room; unfold MEMORY_BYTES at this; omega)]
    simp only [linksArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega

def QK : Word := 0xfffffffffffffe90#64

theorem qk_off (P a b : Word) (h : QK + a = b) : P+QK+a = P+b := by
  rw [BitVec.add_assoc, h]

theorem more_loop_writesK (walk : WalkK im P) (hc : CodeAt im P blockK)
    (link : CodeAt im (P+108) [0x0f5d7263#32])
    (il : 2 ≤ i) (loc : Located 3 (.join m cap l r) i k x)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length) (small : nl ≤ 65535 ∧ nr ≤ 65535)
    {start : Nat} (stable : StableWrites aux i cap start) (lower : start ≤ es.length)
    (x1of : ∀ {s : MachineState} {st : Nat}, aux s st → s.getReg .x1 = P+32)
    (advance : AdvanceQ im (P+QK) aux ys i k x m cap l r L R nl nr)
    (seed remaining : Nat) (len : st+remaining = nl+nr)
    (hp : s.pc = P+32) (ctx : Context s i) (cur : Cursor d3 s i st q)
    (index : s.getReg .x26 = W st) (total : s.getReg .x21 = W (nl+nr)) (keep : aux s st)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es) (mi : MoreI cap nl nr es st q) :
    Amt im s (moreP (htCtx 3 0 ys) m cap k x L R (L.es.take nl) (R.es.take nr)
      (seed+remaining+(cap-es.length)) es st q) (86*(cap-es.length)+167*remaining+7)
      fun t F _ calls => t.pc = P+336 ∧ F.length = es.length+calls ∧
        ∃ step, Prefix aux i cap nl nr t F step := by
  induction remaining using Nat.strong_induction_on generalizing s st es q with
  | h remaining ih =>
    rw [moreP_drain]
    have hi : i < 412 := rows.2.1
    have d := drain_runK walk hc hp il ctx (x1of keep) cur index (by omega) a b loc rows slab ls rs small mi
    refine Amt.bind d (by omega) ?_
    rintro u F cost calls _ ⟨flen,price,cu,au,inv,exit,zu,gu,mu⟩
    have ku := stable lower (by omega : es.length ≤ F.length) au.len keep slab.count au.count zu gu mu
    have num := (gu _ (by decide : Reg.x26 ∉ clob)).trans index
    have sum := (gu _ (by decide : Reg.x21 ∉ clob)).trans total
    by_cases full : cap ≤ F.length
    · rw [if_pos full] at exit ⊢
      exact Amt.pure ⟨exit,flen,st,cu,au,inv,num,sum,ku⟩
    rw [if_neg full] at exit ⊢
    obtain ⟨v,run,pv,gv,mv⟩ := at_endK link exit.1 num sum (by omega) (by omega)
    have mem : MemEqOutside (update i (d3.entry i) es.length F.length) s v :=
      fun j hj => (mv _).trans (mu j hj)
    have pref : Prefix aux i cap nl nr v F st :=
      ⟨cu.keep gv (by decide) (mv _) (mv _),au.move (fun _ _ _ => mv _),inv,
        (gv _ (by decide)).trans num,(gv _ (by decide)).trans sum,
        stable lower (by omega : es.length ≤ F.length) au.len keep slab.count
          (au.move (t := v) (fun _ _ _ => mv _)).count (zu.move (fun _ _ _ => mv _)) (gu.trans gv (by decide) (by decide)) mem⟩
    have sz := au.len
    rw [show seed+remaining+(cap-F.length) = seed+remaining+(cap-F.length-1)+1 by omega,
      moreP,if_neg full,List.length_take,List.length_take,min_eq_left ls,min_eq_left rs]
    by_cases h : st < nl+nr
    · rw [if_pos h] at pv ⊢
      have le : F.length ≤ d3.capacity i := by
        have z : d3.capacity i = cap := rows.2.2.1
        omega
      obtain ⟨w,n,c,step,nc,bill,pw,_,cw,aw,cq,num',sum',kw,lw,rw',rows'⟩ :=
        advance (by rw [pv]; exact (qk_off P 480 112 (by decide)).symm) pref (exit.2.same mv)
          (a.after mem il hi (by omega) (by omega) le)
          (b.after mem il hi (by omega) (by omega) le) ((update.rows hi slab.lo mem).rows rows)
          (by omega) h
      rw [qk_off P 400 32 (by decide)] at pw
      have next : MoreI cap nl nr F (st+1) (newP m (L.es.take nl) (R.es.take nr) st) := by
        have a1 : (L.es.take nl).length = nl := by simp [ls]
        have b1 : (R.es.take nr).length = nr := by simp [rs]
        have z : MoreI cap (L.es.take nl).length (R.es.take nr).length F st [] := by rwa [a1,b1]
        simpa only [a1,b1] using z.read (b := m)
      have recRun := ih (remaining-1) (by omega) (by omega) (by omega) pw cw cq num' sum' kw lw rw' rows' aw next
      rw [show seed+remaining+(cap-F.length-1) = seed+(remaining-1)+(cap-F.length) by omega]
      refine Amt.mono (K := 161+(86*(cap-F.length)+167*(remaining-1)+7)) ?_
        (by omega) (fun _ _ _ _ _ z => z)
      refine Amt.steps (k1 := 161) (run.trans step) (by omega) (by omega) (recRun.mono le_rfl ?_)
      rintro t G _ _ _ ⟨pt,size,post⟩
      exact ⟨pt,by omega,post⟩
    · rw [if_neg h] at pv ⊢
      exact (Amt.steps (k1 := 1) (K := 0) run le_rfl le_rfl (Amt.pure
        (Q := fun t G _ count => t.pc = P+336 ∧ G.length = es.length+(calls+count) ∧
          ∃ step, Prefix aux i cap nl nr t G step) ⟨pv,flen,st,pref⟩)).mono
        (by omega) (fun _ _ _ _ _ z => z)

theorem more_run_writesK (walk : WalkK im P) (hc : CodeAt im P blockK)
    (link : CodeAt im (P+108) [0x0f5d7263#32])
    (il : 2 ≤ i) (loc : Located 3 (.join m cap l r) i k x)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length) (small : nl ≤ 65535 ∧ nr ≤ 65535)
    {start : Nat} (stable : StableWrites aux i cap start) (lower : start ≤ es.length)
    (x1of : ∀ {s : MachineState} {st : Nat}, aux s st → s.getReg .x1 = P+32)
    (advance : AdvanceQ im (P+QK) aux ys i k x m cap l r L R nl nr)
    (hp : s.pc = P) (id : s.getReg .x8 = W i) (cur : Cursor d3 s i st q)
    (index : s.getReg .x26 = W st) (total : s.getReg .x21 = W (nl+nr))
    (keep : ∀ t, RegsPreserved [.x1,.x9,.x18,.x22,.x23,.x27] s t →
      MemEqOutside [(0x1008,0x1010)] s t → t.getReg .x1 = P+32 → aux t st)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es) (mi : MoreI cap nl nr es st q)
    (le : st ≤ nl+nr) :
    Amt im s (moreP (htCtx 3 0 ys) m cap k x L R (L.es.take nl) (R.es.take nr)
      (cap+nl+nr) es st q) (86*(cap-es.length)+167*(nl+nr-st)+15)
      fun t F _ calls => t.pc = P+336 ∧ F.length = es.length+calls ∧
        ∃ step, Prefix aux i cap nl nr t F step := by
  obtain ⟨v,run,pv,ctx,gv,mv⟩ := enterK hc hp slab.high id
  have high (j : Nat) (lo : 0x40000 ≤ j) (hi : j < 2^64) :
      v.getMem (W j) = s.getMem (W j) := by
    apply mv
    unfold W; rw [bv_ofNat_toNat_of_lt hi]
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have valid : d3.top.Valid := Setup.plan_valid 3 0
  have frame : RowFrame d3.top s v := by
    constructor
    · intro y hy o ho _
      change y < 824 at hy
      exact high _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)
    · intro z lo hi
      exact high z (by omega) (by omega)
  have cq := Cursor.frameHash (d := d3.top) cur valid (by omega) rows.2.1 high
  have child {j : Nat} {A : PSt} (jl : 2 ≤ j) (jh : j < 824) (h : ChildAt s j A) :
      ChildAt v j A := by
    obtain ⟨ptr,room,tip,data⟩ := h
    rw [Setup.top_bounds.1] at room
    have low : 0x700000 ≤ d3.entry j := (valid.1 j jl jh).2.1
    refine ⟨?_,by rw [Setup.top_bounds.1]; exact room,tip,data.congr ?_⟩
    · rw [high _ (by unfold stateAddr; omega) (by unfold stateAddr; omega),ptr]
    · intro z l h
      rw [List.length_mapIdx] at h
      exact high z (by omega) (by omega)
  have hi : i < 412 := rows.2.1
  have loop := more_loop_writesK walk hc link il loc ls rs small @stable lower @x1of @advance (es.length+st) (nl+nr-st)
    (by omega) pv ctx.toContext cq ((gv _ (by decide)).trans index) ((gv _ (by decide)).trans total)
    (keep _ gv mv ctx.link) (child (by omega) (by omega) a) (child (by omega) (by omega) b)
    (frame.rows rows) (slab.move (fun j lo hi => high j lo (by unfold MEMORY_BYTES at hi; omega))) mi
  have := mi.len
  rw [show cap+nl+nr = es.length+st+(nl+nr-st)+(cap-es.length) by omega,
    show 86*(cap-es.length)+167*(nl+nr-st)+15 = 8+(86*(cap-es.length)+167*(nl+nr-st)+7) by omega]
  exact Amt.steps (k1 := 8) run le_rfl le_rfl loop

theorem progress_startK (il : 2 ≤ i) (hi : i < 412) (md : d3.modulus i = m)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length)
    (left : s.getReg .x3 = W nl) (right : s.getReg .x4 = W nr)
    (f : Front i m L R nl nr s st)
    (cnt : countAt s (stateAddr i) = start)
    (g : RegsPreserved [.x1,.x9,.x18,.x22,.x23,.x27] s t)
    (mem : MemEqOutside [(0x1008,0x1010)] s t) :
    Progress s i m cap start L R nl nr t st := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry (2*i) := (v.1 _ (by omega) (by change 2*i < 824; omega)).2.1
  have lo' : 0x700000 ≤ d3.entry (2*i+1) := (v.1 _ (by omega) (by change 2*i+1 < 824; omega)).2.1
  have pay {eb n : Nat} (el : 0x700000 ≤ eb) (room : eb+24*n ≤ d3.bucket 1) :
      Payload s t eb n := by
    rw [Setup.top_bounds.1] at room
    apply payload_of_mem
    intro z zl zh
    apply mem
    rw [bv_ofNat_toNat_of_lt (by omega)]; simp; omega
  refine ⟨(g _ (by decide)).trans left,(g _ (by decide)).trans right,
    f.move il hi md (by have := a.high; omega) (by have := b.high; omega) ?_,?_,
    fun r hr => g r (fun h => hr ((by decide : [Reg.x1,.x9,.x18,.x22,.x23,.x27] ⊆ moreRegs) h)),
    pay lo a.high,pay lo' b.high,?_⟩
  · intro p pl _
    apply mem; simp; omega
  · intro p out
    have := out _ (List.mem_cons_self ..)
    apply mem; simp at this ⊢; omega
  · have eq : countAt t (stateAddr i) = start := by
      unfold countAt
      rw [mem]; exact cnt
      rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
      simp [stateAddr]; omega
    rw [eq]
    exact fun _ _ _ => by omega

def completionCodeK := blockK ++ [0x0f5d7263#32] ++ advanceCodeK

theorem completion_lengthK : completionCodeK.length = 84 := rfl

theorem completion_linkK (hc : CodeAt im P completionCodeK) :
    CodeAt im P blockK ∧ CodeAt im (P+108) [0x0f5d7263#32] ∧ CodeAt im (P+QK+480) advanceCodeK := by
  refine ⟨by rw [← BitVec.add_zero P]; exact CodeAt.sub hc 0 27 (by decide),
    CodeAt.sub hc 27 1 (by decide),?_⟩
  rw [qk_off P 480 112 (by decide)]
  exact CodeAt.sub hc 28 56 (by decide)

theorem complete_joinK (walk : WalkK im P) (hc : CodeAt im P completionCodeK)
    (il : 2 ≤ i) (loc : Located 3 (.join m cap l r) i k x)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length) (small : nl ≤ 65535 ∧ nr ≤ 65535)
    (sep : d3.entry (2*i)+24*L.es.length ≤ d3.entry (2*i+1))
    (wl : Wf l L) (wr : Wf r R)
    (hp : s.pc = P) (id : s.getReg .x8 = W i) (cur : Cursor d3 s i st q)
    (index : s.getReg .x26 = W st) (total : s.getReg .x21 = W (nl+nr))
    (left : s.getReg .x3 = W nl) (right : s.getReg .x4 = W nr)
    (f : Front i m L R nl nr s st)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es) (mi : MoreI cap nl nr es st q)
    (le : st ≤ nl+nr) :
    Amt im s (moreP (htCtx 3 0 ys) m cap k x L R (L.es.take nl) (R.es.take nr)
      (cap+nl+nr) es st q) (86*(cap-es.length)+167*(nl+nr-st)+15)
      fun t F _ calls => t.pc = P+336 ∧ F.length = es.length+calls ∧
        ∃ step, Prefix (Progress s i m cap es.length L R nl nr) i cap nl nr t F step := by
  have hi : i < 412 := rows.2.1
  have size : d3.capacity i = cap := rows.2.2.1
  have md : d3.modulus i = m := rows.2.2.2.1
  obtain ⟨body,link,ext⟩ := completion_linkK hc
  let aux := fun (t : MachineState) (st' : Nat) =>
    Progress s i m cap es.length L R nl nr t st' ∧ t.getReg .x1 = P+32
  have stable : StableWrites aux i cap es.length := fun lo le' hi' h c1 c2 cl g m' =>
    ⟨progress_stable il hi md size a b ls rs lo le' hi' h.1 c1 c2 cl g m',(g _ (by decide)).trans h.2⟩
  have advance : AdvanceQ im (P+QK) aux ys i k x m cap l r L R nl nr := by
    intro s' es' st' hp' pref cur' a' b' rows' lt' h'
    obtain ⟨t,n,c,run,nc,bill,pt,x1,rest⟩ :=
      (advanceK ext
        ((qk_off P 1932 1564 (by decide)).symm ▸ walk.idx)
        ((show P+QK-328 = P-696 by rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg]; exact qk_off P (-328) (-696) (by decide)).symm ▸ walk.pub)
        il sep wl wr ls rs small (orig := s) (start := es.length) : AdvanceQ im (P+QK) _ ys i k x m cap l r L R nl nr) hp' ⟨pref.ctx,pref.slab,pref.pairs,pref.num,pref.total,pref.keep.1⟩
      cur' a' b' rows' lt' h'
    obtain ⟨ct,atF,cq,num,sum,kt,rest⟩ := rest
    exact ⟨t,n,c,run,nc,bill,pt,x1,ct,atF,cq,num,sum,⟨kt,x1.trans pref.keep.2⟩,rest⟩
  have run := more_run_writesK walk body link il loc ls rs small (start := es.length) (aux := aux)
    stable le_rfl (fun h => h.2) advance
    hp id cur index total (fun _ g m' h1 => ⟨progress_startK il hi md a b ls rs left right f slab.count g m',h1⟩)
    a b rows slab mi le
  refine run.mono le_rfl ?_
  rintro t F c calls price ⟨pt,len,step,ct,atF,inv,num,sum,keep⟩
  exact ⟨pt,len,step,ct,atF,inv,num,sum,keep.1⟩

theorem join_from_childrenK (walk : WalkK im P) (hc : CodeAt im P completionCodeK)
    (il : 2 ≤ i) (loc : Located 3 (.join m cap l r) i k x)
    {a b : Top.Child} {A B : PSt}
    (wl : Wf l a.1) (wr : Wf r b.1)
    (hp : s.pc = P) (id : s.getReg .x8 = W i) (cur : Cursor d3 s i st q)
    (index : s.getReg .x26 = W st) (total : s.getReg .x21 = W (a.2.1+b.2.1))
    (left : s.getReg .x3 = W a.2.1) (right : s.getReg .x4 = W b.2.1)
    (ca : Completed s (2*i) A a) (cb : Completed s (2*i+1) B b)
    (queues : Packed.Children d3 s i m A B)
    (even : A.es.length = (st+1)/2 ∧ B.es.length = st/2)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es) (mi : MoreI cap A.es.length B.es.length es st q) :
    Amt im s (moreP (htCtx 3 0 ys) m cap k x a.1 b.1 (a.1.es.take a.2.1) (b.1.es.take b.2.1)
      (cap+a.2.1+b.2.1) es st q) (86*(cap-es.length)+167*(a.2.1+b.2.1-st)+15)
      fun t F _ calls => t.pc = P+336 ∧ F.length = es.length+calls ∧ Filled s t i m cap es F a b := by
  have hi : i < 412 := rows.2.1
  have md : d3.modulus i = m := rows.2.2.2.1
  have size : d3.capacity i = cap := rows.2.2.1
  have sum : st ≤ a.2.1+b.2.1 := by have := ca.lower; have := cb.lower; omega
  have front := front_of_children queues even ca.pre cb.pre ca.lower cb.lower ca.links cb.links
  have run := complete_joinK walk hc il loc ca.upper cb.upper
    ⟨ca.short (by omega) (by omega),cb.short (by omega) (by omega)⟩
    (child_separation il hi ca.fit) wl wr hp id cur index total left right front
    ca.child cb.child rows slab (mi.mono ca.lower cb.lower) sum
  refine (Wk.Amt.inv run (Wk.more_pre _ _ _ _ _ _ _ _ _ _ _ _)).mono le_rfl ?_
  rintro t F c calls price ⟨⟨pt,len,step,post⟩,pre⟩
  have z := post.keep.fresh
  rw [post.slab.count] at z
  exact ⟨pt,len,pre,z,
    post.keep.waiting il hi md size ca.child cb.child ca.upper cb.upper
      (C := a.1) (by omega) (by omega) post.keep.ldata ca.waiting,
    post.keep.waiting il hi md size ca.child cb.child ca.upper cb.upper
      (C := b.1) (by omega) (by omega) post.keep.rdata cb.waiting,step,post⟩

def childCodeK := completionCodeK ++ [0x19c00313#32,0x04646863#32] ++ tipIndices
theorem child_lengthK : childCodeK.length = 105 := rfl
theorem child_completionK (hc : CodeAt im P childCodeK) : CodeAt im P completionCodeK := by
  rw [← BitVec.add_zero P]
  exact CodeAt.sub hc 0 84 (by decide)

theorem child_dispatchK (hc : CodeAt im P childCodeK) (hp : s.pc = P+336)
    (id : s.getReg .x8 = W i) (hi : i < 824) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if i < 412 then P+420 else P+344) ∧
      RegsPreserved [.x6] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  refine ⟨_,symRun_reloc whichChild rfl (CodeAt.sub hc 84 2 (by decide)) s hp trivial,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if (s.getReg .x8).ult 412#64 then 4180#64 else 4104#64) + (P+336-4096#64) = _
  have lt : (s.getReg .x8).ult 412#64 = true ↔ i < 412 := by
    simp [id,W,BitVec.ult]; omega
  by_cases h : i < 412
  · rw [if_pos (lt.mpr h),if_pos h]; exact bv_reloc_off P 336 4180 420 rfl
  · rw [if_neg (mt lt.mp h),if_neg h]; exact bv_reloc_off P 336 4104 344 rfl
theorem tip_childK (walk : WalkK im P) (hc : CodeAt im P childCodeK)
    (hp : s.pc = P) (loc : Located 3 (.tip cap) i k x) (id : s.getReg .x8 = W i)
    (hd : d3.top.Descriptors s ys) (rows : Rows d3.top s ys (.tip cap) i k x)
    (ev : Even (.tip cap) (.tip es)) (rest : Restored d3.top s (.tip cap) i (.tip es)) :
    Amt im s (batchP (htCtx 3 0 ys) (.tip cap) k x (.tip es)) (32+68*(cap-es.length))
      fun t a _ calls =>
        calls+es.length = cap ∧ t.pc = P+420 ∧ t.getReg .x2 = s.getReg .x2 ∧
        t.getReg .x8 = W i ∧ d3.top.Descriptors t ys ∧ Completed t i (.tip es) a ∧
        Batch t (.tip cap) i a.1 ∧ MemEqOutside (tipWrites i es.length) s t := by
  have five : cap = 5 := loc.tip.1
  subst cap
  have run := Wk.Amt.inv (batch_tipK walk (completion_linkK (child_completionK hc)).1 hp loc id hd rows ev rest) (Wk.batch_pre _ _ _ _)
  rw [← bind_pure (batchP _ _ _ _ _)]
  refine Amt.bind run (by omega) ?_
  rintro u a c calls price ⟨⟨num,pu,sp,idx,desc,done,fresh,mu⟩,pre⟩
  obtain ⟨F,rfl,len,slab,ih,size,il,room,data⟩ := done
  have hi : i < 824 := ih
  have limit : d3.capacity i = 5 := size
  have bound := room
  rw [Setup.top_bounds.1,len] at bound
  obtain ⟨al,lo,last⟩ := candidates_space (n := 5) slab.lo bound
  have hm : MEMORY_BYTES = 2^24 := rfl
  have indices : CodeAt im (P+344) tipIndices := CodeAt.sub hc 86 19 (by decide)
  obtain ⟨w,go,pw,gw,mw⟩ := child_dispatchK hc pu idx hi
  have large : 412 ≤ i := rows.1
  rw [if_neg (by omega)] at pw
  obtain ⟨v,a,pv,row,base,gv,mv⟩ := tip_base indices pw ((gw _ (by decide)).trans idx)
    hi (eb := d3.entry i) (by rw [mw]; exact slab.ptr) (by omega)
  obtain ⟨t,b,pt,gt,mt,arr,stop⟩ := tip_stores indices pv hi row al lo last base
  have mem : MemEqOutside (tipArea i (candidates (d3.entry i))) u t :=
    fun p h => (mt p h).trans ((mv p).trans (mw p))
  have frame : RowFrame d3.top u t := by
    constructor
    · intro j jh o oh side
      change j < 824 at jh
      apply mem
      rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
      simp only [tipArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      omega
    · intro z zl zh
      apply mem
      rw [bv_ofNat_toNat_of_lt (by omega)]
      simp only [tipArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      omega
  have lo' := slab.lo
  have same : Eqr u t (d3.entry i) (d3.entry i+24*5) := by
    intro z zl zh
    apply mem
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [tipArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have marked := slab.data.move (t := t) (by rwa [List.length_mapIdx,len])
  have ptr : (extractWord32 (t.getMem (W (stateAddr i+8))) 0).toNat = d3.entry i :=
    ((frame.descriptors desc).2 _ (by omega) ih).2
  have cnt : countAt t (stateAddr i) = F.length := by
    unfold countAt
    rw [mem]; exact slab.count
    rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    simp only [tipArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have g : RegsPreserved [.x6,.x9,.x18,.x21,.x22,.x23] u t :=
    (gw.trans gv (by decide) (by decide) : RegsPreserved [.x6,.x9,.x18,.x21,.x23] u v).trans
      gt (by decide) (by decide)
  refine (Amt.steps (k1 := 21) (K := 0) ((go.trans a).trans b) le_rfl le_rfl (Amt.pure ?_)).mono
    (by omega) (fun _ _ _ _ _ h => h)
  rw [BitVec.add_assoc] at pt
  refine ⟨num,pt,(g _ (by decide)).trans sp,(g _ (by decide)).trans idx,frame.descriptors desc,
    ⟨pre,ev,len.ge,limit.ge,?_,fresh.move same,true,ptr,cnt,marked,room,?_,
      List.range 5,List.nodup_range,?_,by rw [List.length_range,limit],rfl,arr,?_⟩,
    ⟨ih,size,il,room,ptr,data.high,marked.1,by simp⟩,?_⟩
  · change F.length ≤ _
    rw [limit,len]; split <;> decide
  · change F.length ≤ _
    omega
  · intro j hj
    change j < F.length
    rw [len]
    exact List.mem_range.mp hj
  · rw [List.length_range]; exact stop
  · intro p out
    rw [mem,mu]
    all_goals
      simp only [tipWrites,tipArea,changes,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true] at out ⊢
      omega



/-- C18 + P5a: the signer's walk (`C18.sgWalk`), stub, `indexSubCode`, `pubSubCode` as the block's `WalkK`. -/
theorem walkS_of (hc : CodeAt im 0x31dc Sr.C18.sgWalk) (low : CodeAt im 0x2e1c Sr.C18.Pair.low)
    (stub : CodeAt im 0x26d4 kgStub)
    (hidx : CodeAt im 0x3fbc indexSubCode) (hpub : CodeAt im 0x36e8 pubSubCode) (hS : CodeAt im 0x3e18 Sr.Packed.sgS) :
    WalkK im 0x39a0 := by
  have e : (0x39a0 : Word)+VK = 0x31dc := by decide
  have e2 : (0x39a0 : Word)+SK = 0x26d4 := by decide
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [e]; exact Sr.C18.sg_hash (Sr.C18.code_at_eq (CodeAt.sub hc 80 2 (by decide)) (by decide)) hS
  · rw [e]; exact Sr.C18.sg_pkt (Sr.C18.code_at_eq (CodeAt.sub hc 66 2 (by decide)) (by decide)) hS
  · rw [e]; exact Sr.C18.code_at_eq (CodeAt.sub hc 82 8 (by decide)) (by decide)
  · rw [e]; exact Sr.C18.code_at_eq (CodeAt.sub hc 12 28 (by decide)) (by decide)
  · rfl
  · exact ⟨low,CodeAt.sub hc 40 24 (by decide)⟩
  · rw [e]; exact Sr.C18.code_at_eq (CodeAt.sub hc 64 2 (by decide)) (by decide)
  · rw [e]; exact Sr.C18.code_at_eq (CodeAt.sub hc 93 9 (by decide)) (by decide)
  · rw [e]; exact Sr.C18.code_at_eq (CodeAt.sub hc 102 4 (by decide)) (by decide)
  · rw [e2]; exact stub
  · exact Sr.C18.code_at_eq hidx (by decide)
  · exact Sr.C18.code_at_eq hpub (by decide)

end FallbackK

end C18

end Sr.TopE.Select.Fallback

end ShrincsGolfCandidate.S2769.Machine

-- Modified 2026-12-21 (Yukon, P5a / S-MOD-SELECT + S-TWINS-16W: shared 20w/13w modular slot indexer and 16w twins unpack; ownerCode tail relocated into freed holes; ours)
-- Yukon, C18: the signer's fallback calls the lazy walk's pieces (idea: RKursatV, submission 979dcf0d, change 18).

namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

namespace Sr.TopE.Select.Fallback
open Packed UO UO.Retry.Twins
open Packed.Setup (d3)
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxHeartbeats 900000
set_option maxRecDepth 8000

variable {im : Image} {pc : Word} {s t u orig : MachineState} {i j eb n : Nat}
  {d : WalkPlan} {es : List PEnt} {ys : List (List Node)} {k x cap : Nat}
  {m : Nat} {l r : Tr} {st nl nr : Nat} {p : Nat × Nat} {q : List (Nat × Nat)}
  {L R : PSt} {aux : MachineState → Nat → Prop}

variable {tip : Bool}
variable {start : Nat}

namespace C18

section C18ScheduleK
open Retry.Left (storedPairs stored_get stored_distinct stored_row stored_mark)
variable {a b : Top.Child} {tl tr : Bool} {leave : BitVec 32} {w : KWords} {F : List PEnt} {base sp : Word}
  {A B : PSt} {nx : Nat} {y : Nat} {U J : List Nat} {remaining : Nat} {pairs : List (Nat × Nat)} {z : Nat}

/-- The sorter entry reached by the order subroutine's call `w.s` at `p+52` (Yukon K5b: `orderCodeK` sits at the end of
the schedule; keygen schedule cuts: RKursatV, submission b9562a43). -/
def sortSiteK (w : KWords) (p : Word) : Word := p + 52 + signExtend21 w.soff

def joinBillK (i m cap start st : Nat) (a b : Top.Child) :=
  86*(cap-start)+167*(a.2.1+b.2.1-st)+16 +
  (arrangeBill i m+56*b.2.2.length+10+28+3*(a.1.es.length+b.1.es.length)+12*cap) +
  (20+(3+73*a.2.2.length+36*cap+78*cap+5))

theorem join_priceK {pairs : List (Nat × Nat)} (il : 2 ≤ i) (hi : i < 412) (md : d3.modulus i = m)
    (lc : d3.capacity (2*i) = l.cap) (rc : d3.capacity (2*i+1) = r.cap)
    (ca : Completed s (2*i) L a) (cb : Completed s (2*i+1) R b)
    (ev : Even (.join m cap l r) (.join es L R st pairs)) :
    14 + (traverseBill l L + (6 + (traverseBill r R +
      (19+joinBillK i m cap es.length st a b)))) ≤
        traverseBill (.join m cap l r) (.join es L R st pairs) := by
  have maxm := inner_modulus il hi
  have la := ca.length
  have lb := cb.length
  have sa := ca.small
  have sb := cb.small
  have al := ca.fit
  have bl := cb.fit
  have le : es.length ≤ cap := ev.1
  have ha := traverse_exact ev.2.2.2.1
  have hb := traverse_exact ev.2.2.2.2
  have h := traverse_exact ev
  simp only [reserve,Tr.cap,SFit.sortTree,SFit.sortNode,Nat.add_zero,if_true,Bool.false_eq_true,
    if_false,Tr.hardAt,tot,nodes] at h
  unfold reserve at ha hb
  simp only [joinBillK,arrangeBill,sortBill,lc,rc]
  split_ifs at al bl <;> omega

def orderHeadK : List (BitVec 32) := [
  0x0084ea83#32,0x0184ec83#32,0x0204bb03#32,
  0x004ad313#32,0x00331313#32,0x00a30bb7#32,0x006b8bb3#32,
  0x00f00537#32,0x00f295b7#32,0x000a8693#32,0x00000893#32,0x00f52a37#32,0x00000c13#32]

/-- Yukon F1: the sorter call is the parameter word `w.s`. -/
def orderCodeK (w : KWords) : List (BitVec 32) := orderHeadK ++ [w.s] ++ batchUsableCode ++ [0x000d8067#32]

shrincs_block orderLoadK := symRun {} (orderHeadK.take 3) 0x1000#64 3

shrincs_block orderSetupK := symRun {} ((orderHeadK.drop 3).take 10) 0x1000#64 10

theorem order_loadK (hc : CodeAt im pc (orderCodeK w)) (hp : s.pc = pc)
    (hi : i < 824) (row : s.getReg .x9 = W (stateAddr i))
    (ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = eb)
    (cnt : countAt s (stateAddr i) = n)
    (last : s.getMem (W (stateAddr i+32)) = W (candidates eb+8*j)) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pc+12 ∧ RegsPreserved [.x21,.x22,.x25] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x21 = W eb ∧
      t.getReg .x25 = W n ∧ t.getReg .x22 = W (candidates eb+8*j) := by
  have link : CodeAt im pc ((orderCodeK w).take 3) := by
    simpa using CodeAt.sub hc 0 3 (by change _ ≤ 30; decide)
  have run := symRun_reloc orderLoadK rfl link s hp (by
    simp only [Result.obligs,orderLoadK.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  refine ⟨_,run,bv_reloc_pc0 pc 12,SymState.regsPreserved rfl s _,fun _ => rfl,?_,?_,?_⟩
  all_goals
    simp only [SymState.toState_getReg,orderLoadK.res,RegFile.get,E.eval,BinOp.eval,row,W,
      bv_ofNat_add (stateAddr i) 8,bv_ofNat_add (stateAddr i) 24,bv_ofNat_add (stateAddr i) 32]
  · rw [← ptr]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord,W]
  · rw [← cnt,countAt]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord]
  · exact last

theorem order_setupK (hc : CodeAt im pc (orderCodeK w)) (hp : s.pc = pc+12)
    (ptr : s.getReg .x21 = W eb) (hi : eb < MEMORY_BYTES) :
    ∃ t, Steps im s 11 11 t ∧ t.pc = sortSiteK w pc ∧ RegsPreserved orderClob s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x1 &&& ~~~1#64 = pc+56 ∧
      t.getReg .x10 = 0xf00000 ∧ t.getReg .x11 = 0xf29000 ∧
      t.getReg .x13 = W eb ∧ t.getReg .x17 = 0 ∧ t.getReg .x20 = 0xf52000 ∧
      t.getReg .x23 = W (candidates eb) ∧ t.getReg .x24 = 0 := by
  have step := symRun_reloc orderSetupK rfl (CodeAt.sub hc 3 10 (by change _ ≤ 30; decide)) s hp trivial
  let v := orderSetupK.res.st.toState s (orderSetupK.res.pc.eval s + ((pc+12)-4096#64))
  have pv : v.pc = pc+52 := bv_reloc_off pc 12 4136 52 rfl
  have go := Steps.of_jal_ra (off := w.soff) ((CodeAt.fetch_at hc 13 w.s rfl v pv).trans w.sdec)
  refine ⟨_,step.trans go,?_,?_,fun _ => rfl,?_,rfl,rfl,ptr,rfl,rfl,?_,rfl⟩
  · change v.pc + signExtend21 w.soff = _
    rw [pv]; rfl
  · have g : RegsPreserved [.x6,.x10,.x11,.x13,.x17,.x20,.x23,.x24] s v :=
      SymState.regsPreserved rfl s _
    intro r hr
    exact (jal_getReg_ne v _ _ (by intro eq; subst r; simp [orderClob] at hr)).trans
      (g _ (fun h => hr (List.mem_cons_of_mem _ h)))
  · change (v.pc+4#64) &&& ~~~1#64 = _
    rw [pv,BitVec.add_assoc]
    apply bv_and_not_one_of_even
    have := hc.2.1
    rw [BitVec.toNat_add,show (52+4#64).toNat = 56 from rfl]; omega
  · change v.getReg .x23 = _
    exact (order_index s _).trans (candidate_index _ ptr hi)

theorem order_returnK (hc : CodeAt im pc (orderCodeK w)) (hp : s.pc = pc+56+60) :
    Steps im s 1 1 (s.setPC (s.getReg .x27 &&& ~~~1#64)) := by
  have hf : fetch im s = some (.base (.JALR .x0 .x27 0)) :=
    (CodeAt.fetch_at hc 29 0x000d8067#32 rfl s (by rw [hp,BitVec.add_assoc]; rfl)).trans rfl
  have hs : ordinaryStep s (.base (.JALR .x0 .x27 0)) =
      some (s.setPC (s.getReg .x27 &&& ~~~1#64)) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,signExtend12]
  exact Steps.step hf hs (Steps.refl _)

theorem order_runK (hc : CodeAt im pc (orderCodeK w)) (sa : CodeAt im (sortSiteK w (pc)) CODE_sort) (hp : s.pc = pc)
    {U : List Nat} {tip : Bool} (il : 2 ≤ i) (hi : i < 824) (small : cap ≤ 10260)
    (row : s.getReg .x9 = W (stateAddr i)) (h : Waiting s i cap tip es U) :
    ∃ t n, Steps im s n n t ∧ n ≤ SFit.sortCost (2*cap)+15*cap+8 ∧
      t.pc = s.getReg .x27 &&& ~~~1#64 ∧ RegsPreserved orderRegs s t ∧
      MemEqOutside (orderWrites i es.length) s t ∧ Ordered t i tip es U := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have al : d3.entry i%8 = 0 := (v.1 i il hi).1
  have lo : 0x700000 ≤ d3.entry i := (v.1 i il hi).2.1
  have bound := h.space
  rw [Setup.top_bounds.1] at bound
  have len := h.room
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨J,nd,ok,le,rfl,src,last⟩ := h.list
  have size : J.length ≤ es.length := by
    have sub : J ⊆ List.range es.length := fun j hj => List.mem_range.mpr (ok j hj)
    simpa using List.Nodup.length_le_of_subset nd sub
  obtain ⟨ca,cl,cu⟩ := candidates_space (n := J.length) lo (by omega)
  obtain ⟨u,load,pu,gu,mu,ptr,cnt,idx⟩ := order_loadK hc hp hi row h.ptr h.count last
  obtain ⟨w,setup,pw,gw,mw,ra,a,b,slab,flag,dst,base,empty⟩ :=
    order_setupK hc pu ptr (by omega)
  have mem (p : Word) : w.getMem p = s.getMem p := (mw _).trans (mu _)
  let F := es.mapIdx (record tip)
  have lf : F.length = es.length := by simp [F]
  have geo : Geo 0xf00000 0xf29000 (d3.entry i) F.length :=
    ⟨by decide,by decide,al,by omega,by omega,by omega,.inl (by omega),.inr (by omega),.inr (by omega)⟩
  have scan : UsableLayout (candidates (d3.entry i)) 0xf52000 (d3.entry i) J.length F.length :=
    ⟨ca,by decide,al,by omega,by omega,by omega,.inr (by omega),.inl (by omega),.inr (by omega)⟩
  have data := h.data.move (t := w) (fun _ _ _ => mem _)
  have sort := sa
  have usable : CodeAt im (pc+56) batchUsableCode := CodeAt.sub hc 14 15 (by change _ ≤ 30; decide)
  obtain ⟨z,k,run,price,pz,_,head,stop,ents,upper,chain,gz,mz,ix⟩ :=
    batch_sort_usable_run sort usable (es := F) J geo scan (.inl cu) (.inl (by omega))
      (by omega) nd (by rwa [lf]) pw ra (by rw [lf,gw _ (by decide),cnt]) a b slab flag
      data.1 data.2 ((gw _ (by decide)).trans idx) base ((gw _ (by decide)).trans ptr)
      dst empty (fun j hj => (mem _).trans (src j hj))
  have exit := order_returnK hc pz
  have g : RegsPreserved orderRegs s z :=
    (gu.trans gw (by decide) (by decide) : RegsPreserved orderRegs s w).trans gz
      (fun _ h => h) (by decide)
  have eq : loneP F J = loneP es J := Top.stored_lone tip es J
  rw [eq] at head stop upper chain ix price
  have ul : (loneP es J).length ≤ J.length := List.length_filter_le _ _
  have bill := sort_cost len
  rw [lf] at price
  refine ⟨_,_,((load.trans setup).trans run).trans exit,by omega,
    congrArg (· &&& ~~~1#64) (g .x27 (by decide)),fun r hr => g r hr,?_,
    ⟨fun j hj => ents j hj,fun j hj => upper j hj,?_,nd.filter _,fun j hj =>
      ok j (List.mem_of_mem_filter hj),head,stop,fun j hj => ix j hj⟩⟩
  · intro p out
    refine (mz p ?_).trans (mem p)
    simp only [orderWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at out ⊢
    omega
  · exact Chain.frameZ (s := z) (t := z.setPC (z.getReg .x27 &&& ~~~1#64))
      (n := es.length) (fun _ _ => rfl) _
      (fun j hj => ok j (List.mem_of_mem_filter hj)) chain

/-- Yukon K5b (keygen schedule cuts: RKursatV, submission b9562a43): the keygen order subroutine sits at the end of the schedule, at `p`. -/
structure OrderAtK (im : Image) (w : KWords) (p : Word) : Prop where
  code : CodeAt im p (orderCodeK w)
  sort : CodeAt im (sortSiteK w p) CODE_sort
  left : CodeAt im (p+120) leftBodyK
  shared : CodeAt im (p-2308) batchMatchCodeP5

/-- The two `jal x27` calls reach `orderCodeK` at `pc+984` (Yukon K5b); the second call returns straight to
the parent block. -/
def arrangeCodeK : List (BitVec 32) := [
  0x00741493#32,0x012484b3#32,0x3d000def#32,
  0x0084e203#32,0x000c0193#32,0x04048493#32,0x3c000def#32] ++ [
  0x0084e503#32,0x00020a93#32,0x00018c13#32,0x00641493#32,0x012484b3#32,
  0x00f525b7#32,0x00100893#32,0x00c4e303#32,0x0044e383#32,0x00339393#32,
  0x007303b3#32] ++ clearCode

shrincs_block toFirstK := symRun {} (arrangeCodeK.take 2) 0x1000#64 2

shrincs_block toSecondK := symRun {} ((arrangeCodeK.drop 3).take 3) 0x1000#64 3

shrincs_block toParentK := symRun {} ((arrangeCodeK.drop 7).take 7) 0x1000#64 7

shrincs_block limitsK := symRun {} ((arrangeCodeK.drop 14).take 4) 0x1000#64 4

theorem to_firstK (hc : CodeAt im pc arrangeCodeK) (hp : s.pc = pc)
    (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc+8 ∧ RegsPreserved [.x9] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x9 = W (stateAddr (2*i)) := by
  have link : CodeAt im pc (arrangeCodeK.take 2) := by simpa using CodeAt.sub hc 0 2 (by decide)
  refine ⟨_,symRun_reloc toFirstK rfl link s hp trivial,bv_reloc_pc0 pc 8,
    SymState.regsPreserved rfl s _,fun _ => rfl,?_⟩
  change (s.getReg .x8 <<< 7) + s.getReg .x18 = _
  rw [id,tbl,BitVec.add_comm]
  unfold W stateAddr
  rw [← bv_ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq]; omega

theorem to_secondK (hc : CodeAt im pc arrangeCodeK) (hp : s.pc = pc+12)
    (hi : i < 412) (row : s.getReg .x9 = W (stateAddr (2*i)))
    (ptr : (extractWord32 (s.getMem (W (stateAddr (2*i)+8))) 0).toNat = d3.entry (2*i)) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pc+24 ∧ RegsPreserved [.x3,.x4,.x9] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x9 = W (stateAddr (2*i+1)) ∧
      t.getReg .x4 = W (d3.entry (2*i)) ∧ t.getReg .x3 = s.getReg .x24 := by
  have run := symRun_reloc toSecondK rfl (CodeAt.sub hc 3 3 (by decide)) s hp (by
    simp only [Result.obligs,toSecondK.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  refine ⟨_,run,bv_reloc_off pc 12 4108 24 rfl,SymState.regsPreserved rfl s _,
    fun _ => rfl,?_,?_,rfl⟩
  · change s.getReg .x9 + 64#64 = _
    rw [row,W,bv_ofNat_add (stateAddr (2*i)) 64]
    congr 1
  · simp only [SymState.toState_getReg,toSecondK.res,RegFile.get,E.eval,BinOp.eval,row,W,
      bv_ofNat_add (stateAddr (2*i)) 8]
    rw [← ptr]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord,W]

theorem call_orderK (hc : CodeAt im pc arrangeCodeK) (sa : OrderAtK im w (pc+984)) (hp : s.pc = pc+8 ∨ s.pc = pc+24)
    {U : List Nat} (il : 2 ≤ i) (hi : i < 824) (small : d3.capacity i ≤ 10260)
    (row : s.getReg .x9 = W (stateAddr i)) (h : Waiting s i (d3.capacity i) tl es U) :
    ∃ t n, Steps im s n n t ∧ n ≤ sortBill i ∧ t.pc = s.pc+4 ∧
      RegsPreserved (.x27 :: orderRegs) s t ∧
      MemEqOutside (orderWrites i es.length) s t ∧ Ordered t i tl es U := by
  have call : ∃ off : BitVec 21, fetch im s = some (.base (.JAL .x27 off)) ∧
      s.pc + signExtend21 off = pc+984 := by
    rcases hp with h|h
    · exact ⟨976,(CodeAt.fetch_at hc 2 _ rfl s h).trans rfl,by rw [h,BitVec.add_assoc]; rfl⟩
    · exact ⟨960,(CodeAt.fetch_at hc 6 _ rfl s h).trans rfl,by rw [h,BitVec.add_assoc]; rfl⟩
  obtain ⟨off,hf,target⟩ := call
  let v := (s.setReg .x27 (s.pc+4)).setPC (pc+984)
  have step : ordinaryStep s (.base (.JAL .x27 off)) = some v := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,v,target]
  have run : Steps im s 1 1 v := Steps.step hf step (Steps.refl _)
  have ret : v.getReg .x27 &&& ~~~1#64 = s.pc+4 := by
    change (s.pc+4) &&& ~~~1#64 = _
    apply bv_and_not_one_of_even
    have := hc.2.1
    rcases hp with h|h
    · rw [h,BitVec.add_assoc,BitVec.toNat_add]; change (pc.toNat+12)%2^64%2=0; omega
    · rw [h,BitVec.add_assoc,BitVec.toNat_add]; change (pc.toNat+28)%2^64%2=0; omega
  obtain ⟨t,n,sort,price,pt,g,m,o⟩ :=
    order_runK sa.code sa.sort (s := v) rfl il hi small row (h.same (fun _ => rfl))
  have gv : RegsPreserved [.x27] s v := setReg_regsPreserved (clob := [.x27]) (rd := .x27) (by decide) s (s.pc+4)
  exact ⟨t,_,run.trans sort,by unfold sortBill; omega,pt.trans ret,
    gv.trans g (by decide) (by decide),fun p out => m p out,o⟩

theorem to_parentK (hc : CodeAt im pc arrangeCodeK) (hp : s.pc = pc+28)
    (hi : i < 412) (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (row : s.getReg .x9 = W (stateAddr (2*i+1)))
    (ptr : (extractWord32 (s.getMem (W (stateAddr (2*i+1)+8))) 0).toNat = d3.entry (2*i+1)) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = pc+56 ∧ RegsPreserved [.x9,.x10,.x11,.x17,.x21,.x24] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ Here t i ∧
      t.getReg .x10 = W (d3.entry (2*i+1)) ∧ t.getReg .x11 = 0xf52000 ∧
      t.getReg .x17 = 1 ∧ t.getReg .x21 = s.getReg .x4 ∧ t.getReg .x24 = s.getReg .x3 := by
  have run := symRun_reloc toParentK rfl (CodeAt.sub hc 7 7 (by decide)) s hp (by
    simp only [Result.obligs,toParentK.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  have g : RegsPreserved [.x9,.x10,.x11,.x17,.x21,.x24] s
      (toParentK.res.st.toState s (toParentK.res.pc.eval s + ((pc+28)-4096#64))) :=
    SymState.regsPreserved rfl s _
  refine ⟨_,run,bv_reloc_off pc 28 4124 56 rfl,g,fun _ => rfl,
    ⟨id,?_,tbl⟩,?_,rfl,rfl,rfl,rfl⟩
  · change (s.getReg .x8 <<< 6) + s.getReg .x18 = _
    rw [id,tbl,BitVec.add_comm]
    unfold W stateAddr
    rw [← bv_ofNat_add]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftLeft_eq]; omega
  · change (extractWord32 (s.getMem (s.getReg .x9+8#64)) 0).zeroExtend 64 = _
    rw [row,W,bv_ofNat_add (stateAddr (2*i+1)) 8,← ptr]
    apply BitVec.eq_of_toNat_eq
    simp [W]

theorem clear_parentK (hc : CodeAt im pc arrangeCodeK) (hp : s.pc = pc+56)
    {bucket : Nat} (hm : 0 < m) (ba : bucket%8 = 0) (be : bucket+8*m ≤ MEMORY_BYTES)
    (row : Packed.RowAt s (stateAddr i) m bucket) (base : s.getReg .x9 = W (stateAddr i)) :
    ∃ t, Steps im s (4+3*m) (4+3*m) t ∧ t.pc = pc+84 ∧ RegsPreserved [.x6,.x7] s t ∧
      (∀ j < m, t.getMem (W (bucket+8*j)) = 0) ∧
      MemEqOutside [(bucket,bucket+8*m)] s t := by
  have ha := row.align
  have hb := row.bound
  have setup := symRun_reloc limitsK rfl (CodeAt.sub hc 14 4 (by decide)) s hp (by
    simp only [Result.obligs,limitsK.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base,W,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let v := limitsK.res.st.toState s (limitsK.res.pc.eval s + ((pc+56)-4096#64))
  have pv : v.pc = pc+72 := bv_reloc_off pc 56 4112 72 rfl
  have gv : RegsPreserved [.x6,.x7] s v := SymState.regsPreserved rfl s _
  have addr : (extractWord32 (s.getMem (s.getReg .x9+8#64)) 1).zeroExtend 64 = W bucket := by
    rw [base,W,bv_ofNat_add (stateAddr i) 8,← row.buckets]
    apply BitVec.eq_of_toNat_eq
    simp
  have len : (extractWord32 (s.getMem (s.getReg .x9)) 1).zeroExtend 64 = W m := by
    rw [base,← row.modulus]
    apply BitVec.eq_of_toNat_eq
    simp
  have last : v.getReg .x7 = W (bucket+8*m) := by
    change (extractWord32 (s.getMem (s.getReg .x9+8#64)) 1).zeroExtend 64 +
      ((extractWord32 (s.getMem (s.getReg .x9)) 1).zeroExtend 64 <<< 3) = _
    rw [addr,len]
    apply BitVec.eq_of_toNat_eq
    simp only [W,BitVec.toNat_shiftLeft,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
    omega
  have link : CodeAt im (pc+72) clearCode := CodeAt.sub hc 18 3 (by decide)
  obtain ⟨t,run,pt,_,g,zero,mem⟩ := clear_run link m hm bucket _ ba be rfl v pv addr last
  rw [BitVec.add_assoc] at pt
  exact ⟨t,setup.trans run,pt,gv.trans g (by decide) (by decide),zero,fun p out => mem p out⟩

theorem order_bothK (hc : CodeAt im pc arrangeCodeK) (sa : OrderAtK im w (pc+984)) (hp : s.pc = pc)
    (il : 1 ≤ i) (hi : i < 412) (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (left : Waiting s (2*i) (d3.capacity (2*i)) tl a.1.es a.2.2)
    (right : Waiting s (2*i+1) (d3.capacity (2*i+1)) tr b.1.es b.2.2)
    (sep : d3.entry (2*i)+24*a.1.es.length ≤ d3.entry (2*i+1))
    (lc : d3.capacity (2*i) ≤ 10260) (rc : d3.capacity (2*i+1) ≤ 10260) :
    ∃ t n, Steps im s n n t ∧ n ≤ sortBill (2*i)+sortBill (2*i+1)+5 ∧ t.pc = pc+28 ∧
      RegsPreserved pairRegs s t ∧ MemEqOutside (pairWrites i a.1.es.length b.1.es.length) s t ∧
      TwoLists t i tl tr a b := by
  obtain ⟨u,first,pu,gu,mu,ru⟩ := to_firstK hc hp id tbl
  obtain ⟨v,n,ls,ln,pv,gv,mv,lv⟩ :=
    call_orderK hc sa (.inl pu) (by omega) (by omega) lc ru (left.same mu)
  rw [pu,BitVec.add_assoc] at pv
  have hm : MEMORY_BYTES = 2^24 := rfl
  have bound := left.space
  rw [Setup.top_bounds.1] at bound
  have val : d3.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry (2*i) := (val.1 _ (by omega) (by change 2*i < 824; omega)).2.1
  have msv : MemEqOutside (orderWrites (2*i) a.1.es.length) s v :=
    fun p out => (mv p out).trans (mu p)
  have rows : Eqr s v 0x40000 0x60000 := Eqr.of_out msv (by decide)
    (by simp [orderWrites]; omega)
  have ptr := (rows (stateAddr (2*i)+8) (by first | omega | unfold stateAddr; omega) (by first | omega | unfold stateAddr; omega))
  obtain ⟨w,second,pw,gw,mw,rw,slab,head⟩ :=
    to_secondK hc pv hi ((gv _ (by decide)).trans ru) (by rw [W,ptr]; exact left.ptr)
  have wr := right.after_order (b := b) (by omega) (by omega) (by omega) sep msv
  obtain ⟨t,k,rs,rn,pt,gt,mt,rt⟩ :=
    call_orderK hc sa (.inr pw) (by omega) (by omega) rc rw (wr.same mw)
  rw [pw,BitVec.add_assoc] at pt
  have eq : Eqr v t (d3.entry (2*i)) (d3.entry (2*i)+24*a.1.es.length) := by
    have e := Eqr.of_out (x := d3.entry (2*i)) (y := d3.entry (2*i)+24*a.1.es.length)
      mt (by omega) (by simp [orderWrites]; omega)
    exact fun p h1 h2 => (e p h1 h2).trans (mw _)
  have chain : LeftList v (2*i) tl a := ⟨lv.data,lv.upper,lv.chain,lv.distinct,lv.valid⟩
  have g : RegsPreserved pairRegs s v := gu.trans gv (by decide) (by decide)
  have g' : RegsPreserved pairRegs v t := gw.trans gt (by decide) (by decide)
  refine ⟨t,_,((first.trans ls).trans second).trans rs,by omega,pt,
    g.trans g' (fun _ h => h) (fun _ h => h),?_,chain.move eq,rt,
    (gt _ (by decide)).trans rw,(gt _ (by decide)).trans slab,
    (gt _ (by decide)).trans (head.trans lv.head)⟩
  intro p out
  refine ((mt p ?_).trans (mw p)).trans (msv p ?_)
  all_goals
    simp only [pairWrites,orderWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at out ⊢
    tauto

theorem TwoLists.finishK (hc : CodeAt im pc arrangeCodeK) (hp : s.pc = pc+28)
    (h : TwoLists s i tl tr a b) (g : Bounds i m a b)
    (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (ptr : (extractWord32 (s.getMem (W (stateAddr (2*i+1)+8))) 0).toNat = d3.entry (2*i+1))
    (row : Packed.RowAt s (stateAddr i) m (d3.bucket i)) :
    ∃ t, Steps im s (7+(4+3*m)) (7+(4+3*m)) t ∧ t.pc = pc+84 ∧
      RegsPreserved pairRegs s t ∧ MemEqOutside [(d3.bucket i,d3.bucket i+8*m)] s t ∧
      Arranged t i m tl tr a b := by
  have hi := g.high
  have hm : MEMORY_BYTES = 2^24 := rfl
  have be := g.stop
  have lo := g.above
  have last := g.last
  have sep := g.sep
  have root := Setup.top_bounds.1
  obtain ⟨u,prep,pu,gu,mu,here,slab,scan,side,base,head⟩ := to_parentK hc hp hi id tbl h.row ptr
  obtain ⟨t,run,pt,gt,clear,mt⟩ := clear_parentK hc pu g.positive g.align (by omega)
    (row_move hi row (fun _ _ _ => mu _)) here.row
  have mem : MemEqOutside [(d3.bucket i,d3.bucket i+8*m)] s t :=
    fun p out => (mt p out).trans (mu p)
  have same : Eqr s t 0 (d3.bucket 1) := Eqr.of_out mem (by omega) (by simp; omega)
  have regs : RegsPreserved pairRegs s t := gu.trans gt (by decide) (by decide)
  refine ⟨t,prep.trans run,pt,regs,mem,g,⟨(regs _ (by decide)).trans id,
    (gt _ (by decide)).trans here.row,(regs _ (by decide)).trans tbl⟩,
    row_move hi row (fun p _ h => same p (by omega) (by omega)),
    h.left.move (fun p _ h => same p (by omega) (by omega)),
    h.right.data.congr ?_,h.right.distinct,h.right.valid,
    (gt _ (by decide)).trans slab,(gt _ (by decide)).trans scan,(gt _ (by decide)).trans side,
    (gt _ (by decide)).trans ((gu _ (by decide)).trans h.right.last),
    (gt _ (by decide)).trans (base.trans h.ptr),(gt _ (by decide)).trans (head.trans h.head),
    ?_,clear⟩
  · rw [List.length_mapIdx]; exact fun p _ h => same p (by omega) (by omega)
  · intro j hj
    have room := g.room
    rw [MachineState.getHalfword,mem]
    · exact h.right.indices j hj
    simp only [List.mem_singleton,forall_eq,W]
    rw [alignToDword_toNat,bv_ofNat_toNat_of_lt (by omega)]
    omega

theorem arrange_runK (hc : CodeAt im pc arrangeCodeK) (sa : OrderAtK im w (pc+984)) (hp : s.pc = pc)
    (il : 1 ≤ i) (hi : i < 412) (md : d3.modulus i = m)
    (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (row : Packed.RowAt s (stateAddr i) m (d3.bucket i))
    (left : Waiting s (2*i) (d3.capacity (2*i)) tl a.1.es a.2.2)
    (right : Waiting s (2*i+1) (d3.capacity (2*i+1)) tr b.1.es b.2.2)
    (sep : d3.entry (2*i)+24*a.1.es.length ≤ d3.entry (2*i+1))
    (lc : d3.capacity (2*i) ≤ 10260) (rc : d3.capacity (2*i+1) ≤ 10260) :
    ∃ t n, Steps im s n n t ∧ n ≤ arrangeBill i m ∧ t.pc = pc+84 ∧
      RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      Arranged t i m tl tr a b := by
  have g := bounds (a := a) (b := b) il hi md sep right rc
  obtain ⟨u,n,run,price,pu,gu,mu,lists⟩ :=
    order_bothK (a := a) (b := b) hc sa hp il hi id tbl left right sep lc rc
  have eq := pair_rows g mu
  obtain ⟨t,fin,pt,gt,mt,ready⟩ :=
    lists.finishK hc pu g ((gu _ (by decide)).trans id) ((gu _ (by decide)).trans tbl)
      (by rw [W,eq _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]; exact right.ptr)
      (row_move hi row eq)
  refine ⟨t,_,run.trans fin,by unfold arrangeBill; omega,pt,
    gu.trans gt (fun _ h => h) (fun _ h => h),?_,ready⟩
  intro p out
  exact (mt p (by simpa only [List.mem_singleton,forall_eq] using out _ (List.mem_cons_self ..))).trans
    (mu p (fun r hr => out r (List.mem_cons_of_mem _ hr)))

theorem Arranged.buildK (hc : CodeAt im pc batchBuildCodeP5) (lb : CodeAt im (pc+2428) leftBodyK) (hp : s.pc = pc)
    (h : Arranged s i m tl tr a b) (wf : Wf r b.1) :
    ∃ t, Steps im s (40*b.2.2.length+1) (55*b.2.2.length+1) t ∧ t.pc = pc+72 ∧
      RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      Queued t i m tl tr a b := by
  let stored := PSt.tip (b.1.es.mapIdx (record tr))
  have len : stored.es.length = b.1.es.length := by simp [stored,PSt.es]
  have val (j : Nat) : (stored.es.getD j default).v = (b.1.es.getD j default).v := by
    change ((b.1.es.mapIdx (record tr)).getD j default).v = _
    by_cases hj : j < b.1.es.length
    · simp [List.getD_eq_getElem?_getD,hj,record]
    · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt hj)]
  have g := h.bounds
  have hm : MEMORY_BYTES = 2^24 := rfl
  have hi := g.high
  have lo := g.first
  have sep := g.sep
  have bound := g.stop
  have endR := g.last
  have above := g.above
  have root := Setup.top_bounds.1
  have be : d3.bucket i+8*m ≤ MEMORY_BYTES := by omega
  have ok (j : Nat) (hj : j ∈ b.2.2.reverse) :
      j < stored.es.length ∧ (InMerkle (stored.at' j) ∨ m=1) := by
    have lt := h.valid j (List.mem_reverse.mp hj)
    refine ⟨len.symm ▸ lt,.inl ?_⟩
    change InMerkle (stored.es.getD j default).v
    rw [val]
    exact node_at wf lt
  obtain ⟨t,run,pt,gt,mem,pay,_,buckets⟩ :=
    batch_build_runG (cw := 0x17500eef#32) (off := 2420#21) (dist := 2428)
      rfl (by rw [BitVec.add_assoc]; rfl) hc lb g.positive g.le g.align be g.right stored (by rw [len]; omega)
      (by rw [len]; exact g.small) (by unfold stateAddr; omega) b.2.2.reverse []
      (by simpa using h.distinct) ok (by simp) s hp 0xf52000 _ (by decide)
      (by rw [List.length_reverse]) g.room (.inr (by omega)) h.scan h.last
      (by simpa only [List.length_reverse] using h.indices) h.row h.here.row h.slab h.side h.right
      (batch_buckets_clear g.align be h.clear)
  rw [List.length_reverse] at run
  rw [len] at mem pay
  rw [List.reverse_reverse,List.append_nil] at buckets
  have same : Eqr s t 0 (d3.entry (2*i+1)) :=
    Eqr.of_out mem (by omega) (by simp; omega)
  refine ⟨t,run,pt,gt.mono (by decide),?_,g,⟨(gt _ (by decide)).trans h.here.id,
    (gt _ (by decide)).trans h.here.row,(gt _ (by decide)).trans h.here.base⟩,
    row_move hi h.row (fun p _ h => same p (by omega) (by omega)),
    h.left.move (fun p _ h => same p (by omega) (by omega)),?_,h.valid,
    (gt _ (by decide)).trans h.slab,(gt _ (by decide)).trans h.base,
    (gt _ (by decide)).trans h.head,?_⟩
  · intro p out
    apply mem
    simp only [arrangeWrites,pairWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at out ⊢
    exact ⟨out.2.2.1,out.1⟩
  · intro j hj
    obtain ⟨h0,h1,h2,_⟩ := pay j (by simpa using hj)
    simp only [EntAt,Val,h0,h1,h2]
    exact h.right j hj
  · simpa only [BatchBuckets,inResidue,val] using buckets

/-- All nodes use the selector's bucket loop. Its dispatcher returns a
non-root to the tables. The old loop body now holds a book fragment. -/
def bookEnd : List (BitVec 32) := [0x00f87833#32, 0x030686b3#32, 0x00263793#32, 0x03d787b3#32, 0x02000813#32, 0x40f80833#32, 0x03070733#32, 0x02071813#32,
  0x00d80833#32, 0x0302b423#32, 0x0382b783#32, 0x02f68833#32, 0x01030333#32, 0x5000006f#32]
def queueCodeK (_ : KWords) :=
  arrangeCodeK ++ [0xa81ff06f#32] ++ buildDispatch ++ bookEnd

shrincs_block sharedEntry := symRun {} [0xa81ff06f#32] 0x1000#64 1

theorem queue_arrangeK (hc : CodeAt im pc (queueCodeK w)) : CodeAt im pc arrangeCodeK := by
  rw [← BitVec.add_zero pc]
  exact CodeAt.sub hc 0 21 (by change _ ≤ 41; decide)

theorem Arranged.branchK (hc : CodeAt im pc (queueCodeK w)) (hp : s.pc = pc+84)
    (h : Arranged s i m tl tr a b) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc-1324 ∧
      RegsPreserved [.x6] s t ∧ (∀ p, t.getMem p = s.getMem p) ∧ Arranged t i m tl tr a b := by
  have link : CodeAt im (pc+84) [0xa81ff06f#32] :=
    CodeAt.sub hc 21 1 (by change _ ≤ 41; decide)
  have run := symRun_reloc sharedEntry rfl link s hp trivial
  refine ⟨_,run,?_,SymState.regsPreserved rfl s _,fun _ => rfl,h.bounds,⟨h.here.id,h.here.row,h.here.base⟩,
    row_move h.bounds.high h.row (fun _ _ _ => rfl),h.left.move (fun _ _ _ => rfl),
    h.right.congr (fun _ _ _ => rfl),h.distinct,h.valid,h.slab,h.scan,h.side,h.last,h.base,
    h.head,fun j hj => h.indices j hj,fun j hj => h.clear j hj⟩
  change 2688#64 + (pc+84-4096#64) = pc-1324
  bv_omega

def MatchJumpK (pc target : Word) (_ : KWords) := pc-1324 = target

theorem Arranged.match_jumpK {target : Word} (hc : CodeAt im pc (queueCodeK w))
    (jump : MatchJumpK pc target w) (hp : s.pc = pc+84)
    (h : Arranged s 1 m false false a b) :
    ∃ t, Steps im s 1 1 t ∧ RegsPreserved [.x6] s t ∧ (∀ p, t.getMem p = s.getMem p) ∧
      Top.RootInputAt target d3 m 0xf52000 a.1 b.1 a.2.2 b.2.2 t := by
  obtain ⟨u,run,pu,gu,mu,hu⟩ := Arranged.branchK hc hp h
  exact ⟨u,run,gu,mu,hu.root (pu.trans jump) (fun _ _ => rfl) (fun _ => rfl)⟩

theorem Arranged.interiorK (hc : CodeAt im pc (queueCodeK w)) (sa : OrderAtK im w (pc+984)) (hp : s.pc = pc+84)
    (il : 2 ≤ i) (h : Arranged s i m tl tr a b) (wf : Wf r b.1) :
    ∃ t, Steps im s (1+(40*b.2.2.length+1)+4) (1+(55*b.2.2.length+1)+4) t ∧
      t.pc = pc+164 ∧ RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      Queued t i m tl tr a b := by
  obtain ⟨u,run,pu,gu,mu,hu⟩ := Arranged.branchK hc hp h
  have sh := sa.shared
  rw [show pc+984-2308 = pc-1324 by bv_omega] at sh
  have link : CodeAt im (pc-1324) batchBuildCodeP5 := by
    rw [← BitVec.add_zero (pc-1324)]
    exact CodeAt.sub sh 0 18 (by decide)
  have args : CodeAt im (pc-1324+72) buildRootArgsCodeP5 := CodeAt.sub sh 18 3 (by decide)
  have cd : CodeAt im (pc-1324+1412) buildDispatch := by
    rw [show pc-1324+1412 = pc+88 by bv_omega]
    exact CodeAt.sub hc 22 5 (by change _ ≤ 41; decide)
  obtain ⟨t,build,pt,gt,mt,done⟩ := Arranged.buildK link
    (by rw [show pc-1324+2428 = pc+984+120 by bv_omega]; exact sa.left) pu hu wf
  obtain ⟨z,exit,pz,gz,mz⟩ := build_out args cd pt
  have rowne : t.getReg .x9 ≠ 0x40040#64 := by
    have hi := h.bounds.high
    rw [done.here.row,Ne,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    change stateAddr i ≠ 0x40040
    unfold stateAddr; omega
  rw [if_neg rowne] at pz
  exact ⟨_,(run.trans build).trans exit,pz.trans (by bv_omega),
    (gu.trans gt (by decide) (fun _ h => h) : RegsPreserved pairRegs s t).trans gz (fun _ h => h) (by decide),
    fun p out => (mz p).trans ((mt p out).trans (mu p)),
    done.after_tables (nr := 0) (gz.mono (by decide)) (fun p _ => mz p)⟩

/-- Yukon K5b (keygen schedule cuts: RKursatV, submission b9562a43): `addi x6,x0,412; bgeu x8,x6,upCodeK`; `leave` is unused. -/
def childQueueCodeK (_leave : BitVec 32) (root : KWords) :=
  childCodeK ++ [0x19c00313#32,0x38647063#32] ++ queueCodeK root

shrincs_block tipReturnK := symRun {} [0x19c00313#32,0x38647063#32] 0x1000#64 2

theorem child_queue_linkK (hc : CodeAt im pc (childQueueCodeK leave w)) :
    CodeAt im pc childCodeK ∧ CodeAt im (pc+428) (queueCodeK w) := by
  constructor
  · rw [← BitVec.add_zero pc]; exact CodeAt.sub hc 0 105 (by change _ ≤ 148; decide)
  · exact CodeAt.sub hc 107 41 (by change _ ≤ 148; decide)

theorem child_routeK (hc : CodeAt im pc (childQueueCodeK leave w)) (hp : s.pc = pc+420)
    (id : s.getReg .x8 = W i) (hi : i < 824) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if i < 412 then pc+428 else pc+1320) ∧
      RegsPreserved [.x6] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  refine ⟨_,symRun_reloc tipReturnK rfl (CodeAt.sub hc 105 2 (by change _ ≤ 148; decide)) s hp trivial,
    ?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if !(s.getReg .x8).ult 412#64 then 4996#64 else 4104#64) + (pc+420-4096#64) = _
  have lt : (!(s.getReg .x8).ult 412#64) = true ↔ ¬ i < 412 := by
    simp [id,W,BitVec.ult]; omega
  by_cases h : i < 412
  · rw [if_neg (mt lt.mp (not_not.mpr h)),if_pos h]; exact bv_reloc_off pc 420 4104 428 rfl
  · rw [if_pos (lt.mpr h),if_neg h]; exact bv_reloc_off pc 420 4996 1320 rfl

theorem join_routeK (hc : CodeAt im pc (childQueueCodeK leave w)) (hp : s.pc = pc+336)
    (id : s.getReg .x8 = W i) (hi : i < 412) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = pc+428 ∧
      RegsPreserved [.x6] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨u,first,pu,gu,mu⟩ := child_dispatchK (child_queue_linkK hc).1 hp id (by omega)
  rw [if_pos hi] at pu
  obtain ⟨t,last,pt,gt,mt⟩ := child_routeK hc pu ((gu _ (by decide)).trans id) (by omega)
  rw [if_pos hi] at pt
  exact ⟨t,first.trans last,pt,gu.trans gt (by decide) (by decide),fun p => (mt p).trans (mu p)⟩

theorem queue_runK (hc : CodeAt im pc (queueCodeK w)) (sa : OrderAtK im w (pc+984)) (hp : s.pc = pc)
    (il : 2 ≤ i) (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (left : Waiting s (2*i) (d3.capacity (2*i)) tl a.1.es a.2.2)
    (right : Waiting s (2*i+1) (d3.capacity (2*i+1)) tr b.1.es b.2.2)
    (sep : d3.entry (2*i)+24*a.1.es.length ≤ d3.entry (2*i+1))
    (lc : Room l) (rc : Room r) (wf : Wf r b.1) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧ c ≤ arrangeBill i m+56*b.2.2.length+6 ∧
      t.pc = pc+164 ∧ RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      Queued t i m tl tr a b := by
  obtain ⟨lo,hi,_,md,row,_,_,lr,rr⟩ := rows
  obtain ⟨u,n,run,price,pu,gu,mu,arr⟩ :=
    arrange_runK (a := a) (b := b) (queue_arrangeK hc) sa hp lo hi md id tbl row left right sep
      (lr.cap.trans_le lc.cap) (rr.cap.trans_le rc.cap)
  obtain ⟨t,build,pt,gt,mt,res⟩ := Arranged.interiorK hc sa pu il arr wf
  exact ⟨t,_,_,run.trans build,by omega,by omega,pt,
    gu.trans gt (fun _ h => h) (fun _ h => h),mu.trans mt,res⟩

theorem _root_.ShrincsGolfCandidate.S2769.Machine.Sr.TopE.Select.Fallback.Filled.queue_taggedC18 (hc : CodeAt im pc (childQueueCodeK leave w)) (sa : OrderAtK im w (pc+428+984)) (hp : s.pc = pc+336)
    (h : Filled orig s i m cap es F a b) (il : 2 ≤ i)
    (rows : Rows d3.top orig ys (.join m cap l r) i k x)
    (fit : a.1.es.length ≤ (if 2*i < 412 then 2 else 1)*d3.capacity (2*i))
    (lc : Room l) (rc : Room r) (wf : Wf r b.1)
    (left : Waiting s (2*i) (d3.capacity (2*i)) tl a.1.es a.2.2)
    (right : Waiting s (2*i+1) (d3.capacity (2*i+1)) tr b.1.es b.2.2) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧ c ≤ arrangeBill i m+56*b.2.2.length+10 ∧
      t.pc = pc+592 ∧ RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      ForMarks t i m cap es.length F a b ∧ Queued t i m tl tr a b := by
  have hi : i < 412 := rows.2.1
  obtain ⟨step,post⟩ := h.post
  obtain ⟨u,go,pu,gu,mu⟩ := join_routeK hc hp post.ctx.id hi
  have frame : RowFrame d3.top s u := ⟨fun _ _ _ _ _ => mu _,fun _ _ _ => mu _⟩
  have ru := frame.rows ((post.keep.inputs il hi).rows rows)
  obtain ⟨t,n,c,run,price,le,pt,gt,mt,done⟩ :=
    queue_runK (a := a) (b := b) (child_queue_linkK hc).2 sa pu il ((gu _ (by decide)).trans post.ctx.id)
      ((gu _ (by decide)).trans post.ctx.base) ru (left.same mu) (right.same mu)
      (child_separation il hi fit) lc rc wf
  rw [BitVec.add_assoc] at pt
  have mem : MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t :=
    fun p out => (mt p out).trans (mu p)
  have same := done.bounds.preserved mem
  have room := parent_space il hi rows.2.2.1
  have low := done.bounds.first
  have len := post.slab.len
  refine ⟨t,_,_,go.trans run,by omega,by omega,pt,gu.trans gt (by decide) (fun _ h => h),
    mem,⟨⟨tl,tr,done⟩,post.slab.below low (by omega) same,
    h.fresh.move (fun p _ h => same p (by omega) (by omega)),room,?_⟩,done⟩
  exact (same 0x1008 (by decide) (by omega)).trans post.ctx.tree

theorem root_from_childrenK (hc : CodeAt im pc (queueCodeK w)) (sa : OrderAtK im w (pc+984)) (hp : s.pc = pc)
    (jump : MatchJumpK pc (base+504) w) (shape : htShape 3 = .join m n l r)
    (id : s.getReg .x8 = 1) (tbl : s.getReg .x18 = 0x40000)
    (desc : d3.top.Descriptors s ys) (data : PairData sp orig s l r a.1 b.1)
    (ca : Completed s 2 A a) (cb : Completed s 3 B b) :
    ∃ t k, Steps im s k k t ∧ k ≤ arrangeBill 1 m+3 ∧
      PairData sp orig t l r a.1 b.1 ∧
      Top.RootInputAt (base+504) d3 m 0xf52000 a.1 b.1 a.2.2 b.2.2 t := by
  obtain ⟨tl,wl⟩ := ca.waiting
  obtain ⟨tr,wr⟩ := cb.waiting
  have left := wl.retag (root_data data.left (by decide))
  have right := wr.retag (root_data data.right (by decide))
  have rows : Rows d3.top s ys (.join m n l r) 1 9 0 := shape ▸ desc.1
  obtain ⟨lo,hi,_,md,row,_,_,lr,rr⟩ := rows
  obtain ⟨lc,rc,_⟩ := rooms shape
  have sep : d3.entry 2+24*a.1.es.length ≤ d3.entry 3 := by
    have fit : a.1.es.length ≤ 2*d3.capacity 2 := ca.fit
    have eq : d3.entry 3 = d3.entry 2+48*d3.capacity 2 :=
      slab_next (i := 2) (by decide) (by decide)
    omega
  obtain ⟨u,n,run,price,pu,gu,mu,arr⟩ :=
    arrange_runK (a := a) (b := b) (queue_arrangeK hc) sa hp lo hi md id tbl row left right sep
      (lr.cap.trans_le lc.cap) (rr.cap.trans_le rc.cap)
  obtain ⟨t,go,gt,mt,ready⟩ := Arranged.match_jumpK hc jump pu arr
  obtain ⟨mem,rows,below⟩ := root_frame arr.bounds data.next
    (t := t) (fun p out => (mt p).trans (mu p out))
  exact ⟨_,_,run.trans go,by omega,⟨(gt _ (by decide)).trans ((gu _ (by decide)).trans data.stack),
    data.mem.trans mem,root_batch data.left (by decide) rows below (fun _ => ready.leftData),
    root_batch data.right (by decide) rows below (fun _ => ready.rightData),data.next⟩,ready⟩

def indexedCodeK (leave : BitVec 32) (root : KWords) := childQueueCodeK leave root ++ tablesCode

theorem indexed_linkK (hc : CodeAt im pc (indexedCodeK leave w)) :
    CodeAt im pc (childQueueCodeK leave w) ∧ CodeAt im (pc+592) tablesCode :=
  Survive.Fold91.split_code hc

theorem _root_.ShrincsGolfCandidate.S2769.Machine.Sr.TopE.Select.Fallback.Filled.index_taggedC18 (hc : CodeAt im pc (indexedCodeK leave w)) (sa : OrderAtK im w (pc+428+984)) (hp : s.pc = pc+336)
    (h : Filled orig s i m cap es F a b) (il : 2 ≤ i)
    (rows : Rows d3.top orig ys (.join m cap l r) i k x)
    (fit : a.1.es.length ≤ (if 2*i < 412 then 2 else 1)*d3.capacity (2*i))
    (smallL : a.2.1 ≤ a.1.es.length) (smallR : b.2.1 ≤ b.1.es.length)
    (room : Room (.join m cap l r)) (wf : Wf r b.1)
    (left : Waiting s (2*i) (d3.capacity (2*i)) tl a.1.es a.2.2)
    (right : Waiting s (2*i+1) (d3.capacity (2*i+1)) tr b.1.es b.2.2) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧
      c ≤ arrangeBill i m+56*b.2.2.length+10+tableBill a b F ∧ t.pc = pc+748 ∧
      RegsPreserved (pairRegs ++ tableRegs) s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length ++ tableArea b) s t ∧
      Indexed t i m cap es.length F a b ∧ Queued t i m tl tr a b := by
  obtain ⟨bound,lc,rc⟩ := room
  have hi : i < 412 := rows.2.1
  obtain ⟨child,table⟩ := indexed_linkK hc
  obtain ⟨u,n,c,first,le,price,pu,gu,mu,marks,q⟩ :=
    h.queue_taggedC18 child sa hp il rows fit lc rc wf left right
  have eq := q.bounds.preserved mu
  have lo := q.bounds.first
  have cntL : countAt u (stateAddr (2*i)) = a.1.es.length := by
    unfold countAt; rw [eq _ (by omega) (by unfold stateAddr; omega)]; exact left.count
  have cntR : countAt u (stateAddr (2*i+1)) = b.1.es.length := by
    unfold countAt; rw [eq _ (by omega) (by unfold stateAddr; omega)]; exact right.count
  have cl : d3.capacity (2*i) ≤ 10260 := rows.2.2.2.2.2.2.2.1.cap.trans_le lc.cap
  have cr : d3.capacity (2*i+1) ≤ 10260 := rows.2.2.2.2.2.2.2.2.cap.trans_le rc.cap
  obtain ⟨step,post⟩ := h.post
  obtain ⟨t,run,pt,gt,mt,done⟩ := marks.tables table pu cntL cntR bound
    (by have := left.room; omega) (by have := right.room; omega) (post.pairs.mono smallL smallR)
  rw [BitVec.add_assoc] at pt
  exact ⟨t,_,_,first.trans run,by omega,by omega,pt,
    gu.trans gt (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h),
    fun p out => (mt p (fun _ h => out _ (List.mem_append_right _ h))).trans
      (mu p (fun _ h => out _ (List.mem_append_left _ h))),done,q.after_tables gt mt⟩

def joinedCodeK (leave : BitVec 32) (root : KWords) := indexedCodeK leave root ++ useCodeK

theorem joined_linkK (hc : CodeAt im pc (joinedCodeK leave w)) :
    CodeAt im pc (indexedCodeK leave w) ∧ CodeAt im (pc+748) useCodeK :=
  Survive.Fold91.split_code hc

theorem _root_.ShrincsGolfCandidate.S2769.Machine.Sr.TopE.Select.Fallback.Filled.readyC18 (hc : CodeAt im pc (indexedCodeK leave w)) (sa : OrderAtK im w (pc+428+984)) (hp : s.pc = pc+336)
    (h : Filled orig s i m cap es F a b) (il : 2 ≤ i)
    (rows : Rows d3.top orig ys (.join m cap l r) i k x)
    (loc : Located 3 (.join m cap l r) i k x)
    (fit : a.1.es.length ≤ (if 2*i < 412 then 2 else 1)*d3.capacity (2*i))
    (smallL : a.2.1 ≤ a.1.es.length) (smallR : b.2.1 ≤ b.1.es.length)
    (room : Room (.join m cap l r)) (wl : Wf l a.1) (wr : Wf r b.1)
    (ba : Batch orig l (2*i) a.1) (bb : Batch orig r (2*i+1) b.1) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧
      c ≤ arrangeBill i m+56*b.2.2.length+10+tableBill a b F ∧ t.pc = pc+748 ∧
      t.getReg .x2 = orig.getReg .x2 ∧ MemEqOutside (indexWrites i m a b) s t ∧
      RowInputs t i m cap k x es.length F a b ∧ Queued t i m (isLeaf l) (isLeaf r) a b := by
  obtain ⟨step,post⟩ := h.post
  obtain ⟨_,left⟩ := h.left
  obtain ⟨_,right⟩ := h.right
  obtain ⟨t,n,c,run,le,price,pt,gt,mem,index,queued⟩ :=
    h.index_taggedC18 hc sa hp il rows fit smallL smallR room wr
      (left.from_batch ba post.keep.ldata) (right.from_batch bb post.keep.rdata)
  obtain ⟨bound,lc,rc⟩ := room
  have hi : i < 412 := rows.2.1
  have cl : d3.capacity (2*i) ≤ 10260 := rows.2.2.2.2.2.2.2.1.cap.trans_le lc.cap
  have cr : d3.capacity (2*i+1) ≤ 10260 := rows.2.2.2.2.2.2.2.2.cap.trans_le rc.cap
  refine ⟨t,n,c,run,le,price,pt,(gt _ (by decide)).trans (post.keep.regs _ (by decide)),mem,
    ⟨index,il,bound,by have := left.room; omega,by have := right.room; omega,loc.join.2.1,
      ?_,fun j hj => node_at wl hj⟩,queued⟩
  have frame := post.keep.inputs il hi
  have hdr : orig.getMem (W (stateAddr i+16)) = W (512+3*4096+x*65536+(k-1)*2^28) :=
    rows.2.2.2.2.2.2.1 (by omega)
  have := loc.1
  have := loc.2.1
  have := queued.bounds.first
  have := queued.bounds.sep
  have := queued.bounds.above
  have := Setup.top_bounds.1
  unfold W at hdr ⊢
  rw [mem,frame.row i (by change i < 824; omega) 16 (by decide) (by decide),hdr]
  · simp [packHdr0,KIND_H_HT,Nat.mod_eq_of_lt (by omega : x < 4096),
      Nat.mod_eq_of_lt (by omega : k-1 < 32)]
  · rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    simp only [arrangeWrites,pairWrites,tableArea,stateAddr,headPad,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega

theorem join_child_countedK {A B : PSt} {pairs : List (Nat × Nat)}
    (hc : CodeAt im pc (joinedCodeK leave w)) (walk : WalkK im pc) (sa : OrderAtK im w (pc+428+984))
    (il : 2 ≤ i) (loc : Located 3 (.join m cap l r) i k x)
    (wl : Wf l a.1) (wr : Wf r b.1)
    (hp : s.pc = pc) (id : s.getReg .x8 = W i) (cur : Cursor d3 s i st pairs)
    (index : s.getReg .x26 = W st) (total : s.getReg .x21 = W (a.2.1+b.2.1))
    (left : s.getReg .x3 = W a.2.1) (right : s.getReg .x4 = W b.2.1)
    (ca : Completed s (2*i) A a) (cb : Completed s (2*i+1) B b)
    (queues : Packed.Children d3 s i m A B)
    (even : A.es.length = (st+1)/2 ∧ B.es.length = st/2)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es) (mi : MoreI cap A.es.length B.es.length es st pairs)
    (desc : d3.top.Descriptors s ys) (room : Room (.join m cap l r))
    (ba : Batch s l (2*i) a.1) (bb : Batch s r (2*i+1) b.1) :
    Amt im s (joinBody (htCtx 3 0 ys) m cap k x a b es st pairs)
      (joinBillK i m cap es.length st a b) fun t z _ calls =>
        calls+es.length ≤ 2*cap ∧ (∃ out, z.1 = .join out a.1 b.1 st pairs) ∧
        t.pc = pc+1320 ∧ t.getReg .x2 = s.getReg .x2 ∧ Here t i ∧ d3.top.Descriptors t ys ∧
        fullCount t i = z.2.1 ∧ Completed t i (.join es A B st pairs) z ∧ Batch t (.join m cap l r) i z.1 ∧
        MemEqOutside (joinWrites i m cap es.length a b) s t := by
  obtain ⟨indexed,scan⟩ := joined_linkK hc
  have pre := child_completionK (child_queue_linkK (indexed_linkK indexed).1).1
  have more := join_from_childrenK walk pre il loc wl wr hp id cur index total left right
    ca cb queues even rows slab mi
  unfold joinBody joinBillK
  refine Amt.bind more (by omega) ?_
  rintro v F cost calls price ⟨pv,len,filled⟩
  obtain ⟨u,n,c,sort,le,fee,pu,stack,mem,d,data⟩ :=
    filled.readyC18 indexed sa pv il rows loc ca.fit ca.upper cb.upper room wl wr ba bb
  obtain ⟨_,post⟩ := filled.post
  obtain ⟨_,wait⟩ := filled.right
  have run := use_run_countedK scan (by rw [show pc+748+0xfffffffffffff698#64 = pc+VK+328 by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl]; exact walk.fex) (by have h := sa.left; rw [bvK1 pc (show (428:Word)+984 = 1412 from rfl), bvK1 pc (show (1412:Word)+120 = 1532 from rfl)] at h; rw [bvK1 pc (show (748:Word)+784 = 1532 from rfl)]; exact h) pu d ys wait.indices.1
  have bill := d.slab.len
  unfold rowsBillK at run
  unfold tableBill at fee
  refine (Amt.steps (k1 := c) (K := (20+(3+73*a.2.2.length+36*F.length+78*cap+5)))
    sort le le_rfl ?_).mono (by omega) (fun _ _ _ _ _ z => z)
  refine Amt.bind run le_rfl ?_
  rintro t ⟨out,J⟩ used hashes bound ⟨paid,pt,res⟩
  have writes := join_writes d filled.pre.length_le ca.upper cb.upper post.keep.mem mem res.mem
  have size : d3.capacity i = cap := rows.2.2.1
  obtain ⟨desc',batch⟩ := res.batch (st := st) (pairs := pairs) d data size desc ba bb cb.fit writes
  exact Amt.pure ⟨by omega,⟨out,rfl⟩,pt.trans (BitVec.add_assoc ..),res.stack.trans stack,res.here,desc',res.full,
    res.completed data.bounds.high size bill filled.pre rfl,batch,writes⟩

/-- Yukon K5b (keygen schedule cuts: RKursatV, submission b9562a43): the keygen ascent without the two `lui x18,0x40` (x18 already holds the
node table base wherever it is read) and with the default prefix counts set before the parent test (a small
parent overwrites them with the loads). Words: root test (2), parity (2), parent block (5: `srli`, the two
defaults, `addi x6,x0,206`, `bgeu`), pointers (2), loads (2), sum (4), restore (2), sibling (2), root (2). -/
def upCodeK : List (BitVec 32) :=
  [0x00300313,0x04640863,0x00147313,0x04030063,0x00145413,0x00500193,0x00500213,0x0ce00313,0x00647a63,0x00741313,0x01230333,0x01c36183,0x05c36203,0x00418ab3,0x00f70e37,0x00341313,0x01c30333,0x00033d03,0xa91ff06f,0x00140413,0xa51ff06f,0x00100413,0xc2dff06f]

/-- Yukon K5b: the order subroutine sits at the end of the schedule, after the ascent. -/
def scheduleK (root : KWords) := downCode ++ joinedCodeK 0x4fc0006f root ++ upCodeK ++ orderCodeK root ++ leftBodyK

theorem schedule_linkK (hc : CodeAt im pc (scheduleK w)) :
    CodeAt im pc downCode ∧ CodeAt im (pc+60) (joinedCodeK 0x4fc0006f w) ∧
    CodeAt im (pc+1380) upCodeK ∧ CodeAt im (pc+1472) (orderCodeK w) ∧ CodeAt im (pc+1592) leftBodyK := by
  obtain ⟨zero,lb⟩ := Survive.Fold91.split_code hc
  obtain ⟨first,ord⟩ := Survive.Fold91.split_code zero
  obtain ⟨second,up⟩ := Survive.Fold91.split_code first
  obtain ⟨a,b⟩ := Survive.Fold91.split_code second
  exact ⟨a,b,up,ord,lb⟩

shrincs_block upRootTestK := symRun {} (upCodeK.take 2) 4096#64 2

shrincs_block upParityK := symRun {} ((upCodeK.drop 2).take 2) 4096#64 2

shrincs_block upSiblingK := symRun {} ((upCodeK.drop 19).take 2) 4096#64 2

shrincs_block upRootK := symRun {} (upCodeK.drop 21) 4096#64 2

theorem up_testK (hc : CodeAt im pc upCodeK) (hp : s.pc = pc)
    (id : s.getReg .x8 = W i) (hi : i < 824) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if i = 3 then pc+84 else pc+8) ∧
      t.getReg .x8 = W i ∧ t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ p, t.getMem p = s.getMem p := by
  have link : CodeAt im pc (upCodeK.take 2) := by simpa using CodeAt.sub hc 0 2 (by decide)
  refine ⟨_,symRun_reloc upRootTestK rfl link s hp trivial,?_,id,rfl,rfl,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if s.getReg .x8 == 3#64 then 4180#64 else 4104#64) + (pc-4096#64) = _
  have eq : (s.getReg .x8 == 3#64) = true ↔ i = 3 := by
    simp [id,W,← BitVec.toNat_inj]; omega
  simp only [eq]
  split
  · exact bv_reloc_pc0 pc 84
  · exact bv_reloc_pc0 pc 8

theorem up_test_sideK (hc : CodeAt im pc upCodeK) (hp : s.pc = pc)
    (id : s.getReg .x8 = W i) (ne : i ≠ 3) (hi : i < 824) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = (if i%2 = 0 then pc+76 else pc+16) ∧
      t.getReg .x8 = W i ∧ t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,run,pv,iv,xv,sv,mv⟩ := up_testK hc hp id hi
  rw [if_neg ne] at pv
  refine ⟨_,run.trans (symRun_reloc upParityK rfl (CodeAt.sub hc 2 2 (by decide)) v pv trivial),
    ?_,iv,xv,sv,mv⟩
  rw [SymState.toState_pc]
  change (if (v.getReg .x8 &&& 1#64) == 0#64 then 4164#64 else 4104#64) + (pc+8-4096#64) = _
  have eq : ((v.getReg .x8 &&& 1#64) == 0#64) = true ↔ i%2 = 0 := by
    rw [iv]
    simp [W,← BitVec.toNat_inj]
  simp only [eq]
  split
  · exact bv_reloc_off pc 8 4164 76 rfl
  · exact bv_reloc_off pc 8 4104 16 rfl

theorem sibling_runK (hc : CodeAt im (pc+1380) upCodeK) (hp : s.pc = pc+1380)
    (id : s.getReg .x8 = W (2*i)) (hi : i < 412) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = pc+4 ∧ t.getReg .x8 = W (2*i+1) ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,run,pv,iv,_,sv,mv⟩ := up_test_sideK hc hp id (by omega) (by omega)
  rw [if_pos (by omega)] at pv
  refine ⟨_,run.trans (symRun_reloc upSiblingK rfl (CodeAt.sub hc 19 2 (by decide)) v pv trivial),
    ?_,?_,sv,mv⟩
  · rw [SymState.toState_pc,BitVec.add_assoc pc 1380 _]
    exact bv_reloc_off pc 1456 2644 4 rfl
  · change v.getReg .x8 + 1#64 = _
    rw [iv]; exact bv_ofNat_add (2*i) 1

theorem root_runK (hc : CodeAt im (pc+1380) upCodeK) (hp : s.pc = pc+1380)
    (id : s.getReg .x8 = W 3) (tbl : s.getReg .x18 = 0x40000) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = pc+488 ∧ t.getReg .x8 = 1 ∧ t.getReg .x18 = 0x40000 ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,run,pv,_,xv,sv,mv⟩ := up_testK hc hp id (by decide)
  rw [if_pos rfl] at pv
  refine ⟨_,run.trans (symRun_reloc upRootK rfl (CodeAt.sub hc 21 2 (by decide)) v pv trivial),
    ?_,rfl,xv.trans tbl,sv,mv⟩
  rw [SymState.toState_pc,BitVec.add_assoc pc 1380 _]
  exact bv_reloc_off pc 1464 3120 488 rfl

shrincs_block upParentK := symRun {} ((upCodeK.drop 4).take 5) 4096#64 5

shrincs_block upPtrsK := symRun {} ((upCodeK.drop 9).take 2) 4096#64 2

shrincs_block upReadK := symRun {} ((upCodeK.drop 11).take 2) 4096#64 2

shrincs_block upSumK := symRun {} ((upCodeK.drop 13).take 4) 4096#64 4

shrincs_block upRestoreK := symRun {} ((upCodeK.drop 17).take 2) 4096#64 2

/-- Yukon K5b: `srli`, the two defaults, `addi x6,x0,206`, `bgeu`; x18 is carried through. -/
theorem parent_runK (hc : CodeAt im pc upCodeK) (hp : s.pc = pc)
    (id : s.getReg .x8 = W (2*i+1)) (il : 2 ≤ i) (hi : i < 412) :
    ∃ t, Steps im s 9 9 t ∧ t.pc = (if i < 206 then pc+36 else pc+52) ∧
      t.getReg .x8 = W i ∧ t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x3 = W 5 ∧ t.getReg .x4 = W 5 ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,run,pv,iv,xv,sv,mv⟩ := up_test_sideK hc hp id (by omega) (by omega)
  rw [if_neg (by omega)] at pv
  have shift : v.getReg .x8 >>> 1 = W i := by
    rw [iv]
    apply BitVec.eq_of_toNat_eq
    simp [W,Nat.shiftRight_eq_div_pow]; omega
  refine ⟨_,run.trans (symRun_reloc upParentK rfl (CodeAt.sub hc 4 5 (by decide)) v pv trivial),
    ?_,shift,xv,rfl,rfl,sv,mv⟩
  rw [SymState.toState_pc]
  change (if !(v.getReg .x8 >>> 1).ult 206#64 then 4132#64 else 4116#64) + (pc+16-4096#64) = _
  have lt : (!(v.getReg .x8 >>> 1).ult 206#64) = true ↔ ¬ i < 206 := by
    simp [shift,W,BitVec.ult]; omega
  by_cases h : i < 206
  · rw [if_neg (mt lt.mp (not_not.mpr h)),if_pos h]; exact bv_reloc_off pc 16 4116 36 rfl
  · rw [if_pos (lt.mpr h),if_neg h]; exact bv_reloc_off pc 16 4132 52 rfl

/-- Yukon K5b: a small parent loads both prefix counts (4 steps); a large one keeps the defaults. -/
theorem read_bothK (hc : CodeAt im pc upCodeK)
    (hp : s.pc = if i < 206 then pc+36 else pc+52) (id : s.getReg .x8 = W i)
    (tbl : i < 206 → s.getReg .x18 = 0x40000) (d3 : s.getReg .x3 = W 5) (d4 : s.getReg .x4 = W 5)
    (hi : i < 412) :
    ∃ t n, Steps im s n n t ∧ n ≤ 4 ∧ t.pc = pc+52 ∧ t.getReg .x8 = W i ∧
      t.getReg .x3 = W (prefixCount s (2*i)) ∧ t.getReg .x4 = W (prefixCount s (2*i+1)) ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  by_cases small : i < 206
  · rw [if_pos small] at hp
    have first := symRun_reloc upPtrsK rfl (CodeAt.sub hc 9 2 (by decide)) s hp trivial
    let v := upPtrsK.res.st.toState s (upPtrsK.res.pc.eval s + (pc+36-4096#64))
    have pv : v.pc = pc+44 := bv_reloc_off pc 36 4104 44 rfl
    have row : v.getReg .x6 = W (stateAddr (2*i)) := child_ptr id (tbl small)
    have next := symRun_reloc upReadK rfl (CodeAt.sub hc 11 2 (by decide)) v pv (by
      simp only [Result.obligs,upReadK.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
        accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
        BitVec.toNat_ofNat]
      omega)
    simp only [prefixCount,if_pos (by omega : 2*i < 412),if_pos (by omega : 2*i+1 < 412)]
    exact ⟨_,_,first.trans next,le_rfl,bv_reloc_off pc 44 4104 52 rfl,id,read_prefix row 0,
      read_prefix row 1,rfl,fun _ => rfl⟩
  · rw [if_neg small] at hp
    simp only [prefixCount,if_neg (by omega : ¬2*i < 412),if_neg (by omega : ¬2*i+1 < 412)]
    exact ⟨s,0,Steps.refl _,by decide,hp,id,d3,d4,rfl,fun _ => rfl⟩

theorem ascend_runK (hc : CodeAt im (pc+1380) upCodeK) (hp : s.pc = pc+1380)
    (id : s.getReg .x8 = W (2*i+1)) (il : 2 ≤ i) (hi : i < 412)
    (tbl : i < 206 → s.getReg .x18 = 0x40000)
    (saved : s.getMem (W (checkpoint i)) = W st)
    (lft : prefixCount s (2*i) = nl) (rgt : prefixCount s (2*i+1) = nr) :
    ∃ t n, Steps im s n n t ∧ n ≤ 19 ∧ t.pc = pc+60 ∧ t.getReg .x8 = W i ∧
      t.getReg .x26 = W st ∧ t.getReg .x21 = W (nl+nr) ∧
      t.getReg .x3 = W nl ∧ t.getReg .x4 = W nr ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,a,pv,iv,xv,v3,v4,sv,mv⟩ := parent_runK hc hp id il hi
  obtain ⟨u,n,b,le,pu,iu,left,right,su,mu⟩ := read_bothK hc pv iv (fun h => xv.trans (tbl h)) v3 v4 hi
  have eq (j : Nat) : prefixCount v j = prefixCount s j := by simp only [prefixCount,fullCount,mv]
  rw [eq,lft] at left
  rw [eq,rgt] at right
  have sum := symRun_reloc upSumK rfl (CodeAt.sub hc 13 4 (by decide)) u pu trivial
  let z := upSumK.res.st.toState u (upSumK.res.pc.eval u + (pc+1380+52-4096#64))
  have pz : z.pc = pc+1380+68 := bv_reloc_off (pc+1380) 52 4112 68 rfl
  have addr : z.getReg .x6 = W (checkpoint i) := checkpoint_ptr iu
  have last := symRun_reloc upRestoreK rfl (CodeAt.sub hc 17 2 (by decide)) z pz (by
    simp only [Result.obligs,upRestoreK.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,addr,W,checkpoint,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  refine ⟨_,_,((a.trans b).trans sum).trans last,by change 9+n+4+2 ≤ 19; omega,?_,iu,?_,
    (congrArg₂ (· + ·) left right).trans (bv_ofNat_add ..),left,right,su.trans sv,
    fun p => (mu p).trans (mv p)⟩
  · rw [SymState.toState_pc,BitVec.add_assoc pc 1380 _]
    exact bv_reloc_off pc 1448 2708 60 rfl
  · simp only [SymState.toState_getReg,upRestoreK.res,RegFile.get,E.eval]
    rw [addr]
    exact (mu _).trans ((mv _).trans saved)


/-- Yukon K5b (keygen schedule cuts: RKursatV, submission b9562a43): the tip glue's `bgeu` goes straight to the ascent. -/
theorem tip_leaveK (hc : CodeAt im pc (joinedCodeK 0x4fc0006f w))
    (hp : s.pc = pc+420) (id : s.getReg .x8 = W i) (il : 412 ≤ i) (hi : i < 824) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc+1320 ∧ t.getReg .x8 = W i ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,run,pv,gv,mv⟩ := child_routeK (indexed_linkK (joined_linkK hc).1).1 hp id hi
  rw [if_neg (by omega)] at pv
  exact ⟨v,run,pv,(gv _ (by decide)).trans id,gv .x2 (by decide),mv⟩

structure VisitedK (pc : Word) (s t : MachineState) (i : Nat) (l : Tr) (L : PSt)
    (a : Top.Child) : Prop where
  exit : t.pc = pc+1380
  id : t.getReg .x8 = W i
  foot : Foot i L.es.length s t
  ready : ReadyChild t i l L a
  wf : Wf l a.1
  /-- Yukon K5b (keygen schedule cuts: RKursatV, submission b9562a43): a join's visit ends with the node table base in x18. -/
  base : i < 412 → t.getReg .x18 = 0x40000

def VisitK (im : Image) (pc : Word) (l : Tr) :=
  ∀ {s : MachineState} {ys : List (List Node)} {L : PSt} {i k x : Nat},
    s.pc = pc+4 → s.getReg .x8 = W i → 2 ≤ i → Located 3 l i k x →
    d3.top.Descriptors s ys → Rows d3.top s ys l i k x → Room l →
    Even l L → Wf l L → Pd l L → Restored d3.top s l i L →
    Amt im s (batchP (htCtx 3 0 ys) l k x L) (traverseBill l L) fun t a _ calls =>
      VisitedK pc s t i l L a ∧ calls + tot L ≤ l.hardAt

theorem tip_priceK (ev : es.length ≤ 5) : 3+(32+68*(5-es.length)+3) ≤
    traverseBill (.tip 5) (.tip es) := by
  have eq := traverse_exact (l := .tip 5) (L := .tip es) ev
  simp only [reserve,Tr.cap,Tr.hardAt,SFit.sortTree,SFit.sortNode,if_true,
    Bool.false_eq_true,if_false,tot,nodes] at eq
  omega

theorem tip_visitK (hc : CodeAt im pc (scheduleK w)) (walk : WalkK im (pc+60)) (cap : Nat) : VisitK im pc (.tip cap) := by
  intro s ys L i k x hp id il loc hd rows _ ev wf _ data
  cases L with
  | join => exact ev.elim
  | tip es =>
    have five : cap = 5 := loc.tip.1
    subst cap
    have low : 412 ≤ i := rows.1
    have hi : i < 824 := rows.2.1
    have size : es.length ≤ 5 := ev
    obtain ⟨down,code,_,_⟩ := schedule_linkK hc
    obtain ⟨v,start,pv,iv,_,sv,mv⟩ := schedule_test down hp id hi
    rw [if_neg (by omega)] at pv
    have f : Foot i es.length s v := Foot.same sv mv
    have desc := f.rows.descriptors hd
    have child := (child_queue_linkK (indexed_linkK (joined_linkK code).1).1).1
    have run := tip_childK walk child pv loc iv desc (f.rows.rows rows) ev
      ((intact_same mv).restore il rows data ev wf)
    let c := htCtx 3 0 ys
    have result : PathInv (fun z : Top.Child => z.2.1 = 5 ∧ ∃ F, z.1 = .tip F)
        (batchP c (.tip 5) k x (.tip es)) := by
      rw [batchP]
      refine PathInv.bind (tips_wf c (fun _ _ _ => rfl) k x _ es wf.2) fun E h => ?_
      exact ⟨show E.length = 5 by have := h.1; omega,E,rfl⟩
    have sim := Wk.Amt.inv (Wk.Amt.inv run result) (batch_wf c (fun _ _ _ => rfl) _ k x _ wf)
    apply Amt.mono (K := 3+(32+68*(5-es.length)+3)) _ (tip_priceK size) (fun _ _ _ _ _ h => h)
    apply Amt.steps start le_rfl le_rfl
    rw [← bind_pure (batchP _ _ _ _ _)]
    refine Amt.bind sim (Nat.le_add_right ..) ?_
    rintro u a cost calls bound ⟨⟨⟨number,pu,sp,idx,du,ca,ba,mem⟩,len,F,eq⟩,good,_⟩
    obtain ⟨t,leave,pt,it,stack,mt⟩ := tip_leaveK code pu idx low hi
    have g : Foot i es.length u t := Foot.same stack mt
    have span := span_of il hi
    have ready : ReadyChild u i (.tip 5) (.tip es) a := by
      refine ⟨by rw [prefixCount,if_neg (by omega),len],ca,?_,ba⟩
      have fit : a.1.es.length ≤ slots i := ca.fit
      rw [eq] at fit ⊢
      exact fit
    have body := Foot.ofTip span rows.2.2.1 size sp mem
    have le : 2 ≤ 32+68*(5-es.length)+3-cost := by omega
    refine (Amt.steps (k1 := 2) (K := 0) leave le_rfl le_rfl (Amt.pure ?_)).mono
      le (fun _ _ _ _ _ r => r)
    exact ⟨⟨pt.trans (BitVec.add_assoc ..),it,(f.trans body).trans g,
      ready.move span (g.rows.descriptors du) (intact_same mt),good,fun h => absurd h (by omega)⟩,number.le⟩

theorem join_returnK (hc : CodeAt im pc (scheduleK w)) (walk : WalkK im (pc+60)) (sa : OrderAtK im w (pc+60+428+984)) (il : 2 ≤ i)
    (loc : Located 3 (.join m cap l r) i k x) (hd : d3.top.Descriptors orig ys)
    (rows : Rows d3.top orig ys (.join m cap l r) i k x) (room : Room (.join m cap l r))
    (ev : Even (.join m cap l r) (.join es L R st pairs))
    (wf : Wf (.join m cap l r) (.join es L R st pairs))
    (pd : Pd (.join m cap l r) (.join es L R st pairs))
    (rest : Restored d3.top orig (.join m cap l r) i (.join es L R st pairs))
    (saved : orig.getMem (W (checkpoint i)) = W st)
    (left : Foot (2*i) L.es.length orig s) (ready : ReadyChild s (2*i) l L a)
    (wa : Wf l a.1) (right : VisitedK pc s u (2*i+1) r R b) :
    Amt im u (joinBody (htCtx 3 0 ys) m cap k x a b es st pairs)
      (19+joinBillK i m cap es.length st a b) fun t z _ calls =>
        (Wf (.join m cap l r) z.1 → VisitedK pc orig t i (.join m cap l r) (.join es L R st pairs) z) ∧
        calls+es.length ≤ 2*cap := by
  obtain ⟨_,code,upCodeK,_⟩ := schedule_linkK hc
  have hi : i < 412 := rows.2.1
  have span := span_of il (by omega)
  obtain ⟨keep,save,le,re⟩ := child_frames il hi
    (lazy_size rows.2.2.2.2.2.2.2.1 ev.2.2.2.1) (lazy_size rows.2.2.2.2.2.2.2.2 ev.2.2.2.2) left right.foot
  have cu := ready.afterRight (by omega) hi (right.foot.rows.descriptors (left.rows.descriptors hd)) right.foot
  obtain ⟨v,n,run,cost,pv,iv,idx,total,lft,rgt,sp,mv⟩ :=
    ascend_runK upCodeK right.exit right.id il hi (fun h => right.base (by omega)) (save.trans saved) cu.full
      right.ready.full
  have pre : Foot i es.length orig v :=
    ((left.up (e := 0) (by omega) (by decide)).trans
      (right.foot.up (by omega) (by decide))).trans (Foot.same sp mv)
  have desc := pre.rows.descriptors hd
  have input := parent_input il rows ev wf rest desc (keep.trans fun _ _ _ => mv _)
    (eqr_chain le (fun _ _ _ => mv _)) (eqr_chain re (fun _ _ _ => mv _))
  have ca := cu.move (span_of (by omega) (by omega)) desc (intact_same mv)
  have cb := right.ready.move (span_of (by omega) (by omega)) desc (intact_same mv)
  apply Amt.steps run cost cost
  refine (join_child_countedK code walk sa il loc wa right.wf pv iv input.cursor idx total lft rgt ca.done cb.done
    input.children ⟨ev.2.1,ev.2.2.1⟩ (pre.rows.rows rows) input.slab pd.1 desc room ca.batch cb.batch).mono le_rfl ?_
  rintro t z _ _ _ ⟨paid,⟨out,eq⟩,pt,stack,here,_,full,done,batch,mem⟩
  have foot := Foot.join span hi ev.1 rows.2.2.1 rows.2.2.2.1 ca.done.fit cb.done.fit stack mem
  refine ⟨fun good => ⟨pt.trans (BitVec.add_assoc ..),here.id,pre.trans foot,
    ⟨?_,done,?_,batch⟩,good,fun _ => here.base⟩,paid⟩
  · rw [prefixCount,if_pos hi]; exact full
  · have size : z.1.es.length ≤ slots i := done.fit
    rw [eq] at size ⊢
    exact ⟨size,ca.sized,cb.sized⟩

theorem join_visitK (hc : CodeAt im pc (scheduleK w)) (walk : WalkK im (pc+60)) (sa : OrderAtK im w (pc+60+428+984)) (vl : VisitK im pc l) (vr : VisitK im pc r) :
    VisitK im pc (.join m cap l r) := by
  intro s ys S i k x hp id il loc hd rows room ev wf pd rest
  cases S with
  | tip => exact ev.elim
  | join es L R st pairs =>
    have hi : i < 412 := rows.2.1
    have span := span_of il (by omega)
    have even : L.es.length = (st+1)/2 ∧ R.es.length = st/2 := ⟨ev.2.1,ev.2.2.1⟩
    obtain ⟨down,_,upCodeK,_⟩ := schedule_linkK hc
    obtain ⟨v,start,pv,iv,stack,saved,mem⟩ := descend_run (st := st) down hp id hi (by
      rw [restored_count rest.2.2.2.2.1,restored_count rest.2.2.2.2.2]; omega)
    have f := Foot.store span (lazy_size rows ev) stack mem
    have desc := f.rows.descriptors hd
    have rs := f.rows.rows rows
    have data := (descend_intact span mem).restore il rows rest ev wf
    have rl := rs.2.2.2.2.2.2.2.1
    have rr := rs.2.2.2.2.2.2.2.2
    have price := join_room ev
    suffices h : Amt im s (batchP (htCtx 3 0 ys) (.join m cap l r) k x (.join es L R st pairs))
        (traverseBill (.join m cap l r) (.join es L R st pairs)) (fun t z _ calls =>
          (Wf (.join m cap l r) z.1 → VisitedK pc s t i (.join m cap l r) (.join es L R st pairs) z) ∧
          calls + tot (.join es L R st pairs) ≤ (Tr.join m cap l r).hardAt) by
      exact (Wk.Amt.inv h (batch_wf _ (fun _ _ _ => rfl) _ k x _ wf)).mono le_rfl
        (fun _ _ _ _ _ p => ⟨p.1.1 p.2.1,p.1.2⟩)
    rw [batchP_join]
    let bill := traverseBill (.join m cap l r) (.join es L R st pairs)
    apply Amt.mono (K := 14+(bill-14)) _ (by unfold bill; omega) (fun _ _ _ _ _ p => p)
    apply Amt.steps start le_rfl le_rfl
    refine Amt.bind (vl pv iv (by omega) loc.join.2.2.1 desc rl room.2.1 ev.2.2.2.1 wf.2.2.1
      pd.2.1 data.2.2.2.2.1) (by unfold bill; omega) ?_
    rintro t a ka na ka' ⟨left,paid⟩
    obtain ⟨u,go,pu,iu,su,mu⟩ := sibling_runK upCodeK left.exit left.id hi
    have fl := left.foot.trans (Foot.same su mu)
    have du := fl.rows.descriptors desc
    have ra := left.ready.move (span_of (by omega) (by omega)) du (intact_same mu)
    have safe := fl.other (k := 2*i+1) (fun _ p q => Sub.neZ (by omega) p q)
    have init := safe.restore (by omega) rr data.2.2.2.2.2 ev.2.2.2.2 wf.2.2.2
    apply Amt.mono (K := 6+(bill-14-ka-6)) _ (by unfold bill; omega) (fun _ _ _ _ _ p => p)
    apply Amt.steps go le_rfl le_rfl
    refine Amt.bind (vr pu iu (by omega) loc.join.2.2.2 du (fl.rows.rows rr) room.2.2
      ev.2.2.2.2 wf.2.2.2 pd.2.2 init) (by unfold bill; omega) ?_
    rintro y b kb nb kb' ⟨right,paid'⟩
    have ca := ra.afterRight (by omega) hi (right.foot.rows.descriptors du) right.foot
    have total := join_priceK il hi rows.2.2.2.1 rl.cap rr.cap ca.done right.ready.done ev
    refine (join_returnK hc walk sa il loc desc rs room ev wf pd data saved fl ra left.wf right).mono
      (by unfold bill; omega) ?_
    rintro z c _ _ _ ⟨endAt,count⟩
    refine ⟨fun good => ?_,by simp only [tot,Tr.hardAt]; omega⟩
    have finish := endAt good
    exact { finish with foot := f.trans finish.foot }

theorem visitK (hc : CodeAt im pc (scheduleK w)) (walk : WalkK im (pc+60)) (sa : OrderAtK im w (pc+60+428+984)) (l : Tr) : VisitK im pc l := by
  induction l with
  | tip cap => exact tip_visitK hc walk cap
  | join _ _ _ _ vl vr => exact join_visitK hc walk sa vl vr

theorem schedule_runsK (hc : CodeAt im pc (scheduleK w)) (walk : WalkK im (pc+60)) (sort : CodeAt im (sortSiteK w (pc+1472)) CODE_sort)
    (jump : MatchJumpK (pc+488) (base+504) w) (shared : CodeAt im (pc+60+428+984-2308) batchMatchCodeP5) :
    Runs im base pc sp := by
  intro s ys m n l r L R shape hp stack hd el er wl wr pl pr dl dr
  have loc : Located 3 (.join m n l r) 1 9 0 := shape ▸ located_top
  have rows : Rows d3.top s ys (.join m n l r) 1 9 0 := shape ▸ hd.1
  obtain ⟨_,_,_,_,_,_,_,rl,rr⟩ := rows
  obtain ⟨lc,rc,_⟩ := rooms shape
  obtain ⟨lcost,rcost⟩ := root_price shape el er rl.cap rr.cap
  obtain ⟨down,code,upCodeK,order,lb⟩ := schedule_linkK hc
  have sa : OrderAtK im w (pc+60+428+984) :=
    ⟨by rw [BitVec.add_assoc,BitVec.add_assoc]; exact order,by rw [BitVec.add_assoc,BitVec.add_assoc]; exact sort,
      by rw [bvK1 pc (show (60:Word)+428 = 488 from rfl),bvK1 pc (show (488:Word)+984 = 1472 from rfl),
        bvK1 pc (show (1472:Word)+120 = 1592 from rfl)]; exact lb, shared⟩
  refine ⟨0xf52000,fun t a => VisitedK pc s t 2 l L a,?_,?_⟩
  · obtain ⟨v,start,pv,iv,sv,mv⟩ := schedule_start down hp
    have f : Foot 2 L.es.length s v := Foot.same sv mv
    apply Amt.mono _ lcost (fun _ _ _ _ _ h => h)
    apply Amt.steps start le_rfl le_rfl
    refine (visitK hc walk sa l pv iv (by decide) loc.join.2.2.1 (f.rows.descriptors hd) (f.rows.rows rl)
      lc el wl pl ((intact_same mv).restore (by decide) rl dl el wl)).mono le_rfl ?_
    rintro t a _ _ _ ⟨left,paid⟩
    exact ⟨{left with foot := f.trans left.foot},paid⟩
  intro t a left _ _ _
  obtain ⟨u,go,pu,iu,su,mu⟩ := sibling_runK (i := 1) upCodeK left.exit left.id (by decide)
  have f := left.foot.trans (Foot.same su mu)
  have du := f.rows.descriptors hd
  have ra := left.ready.move (span_of (by decide) (by decide)) du (intact_same mu)
  have safe := f.other (k := 3) (fun _ p q => Sub.neZ (i := 1) (by decide) p q)
  have init := safe.restore (by decide) rr dr er wr
  have h := visitK hc walk sa r pu iu (by decide) loc.join.2.2.2 du (f.rows.rows rr) rc er wr pr init
  apply Amt.mono _ rcost (fun _ _ _ _ _ p => p)
  apply Amt.steps go le_rfl le_rfl
  rw [← bind_pure (batchP _ _ _ _ _)]
  refine Amt.bind h (Nat.le_add_right ..) ?_
  rintro y b kb nb kb' ⟨right,paid⟩
  obtain ⟨v,ret,pv,iv,tbl,sv,mv⟩ := root_runK upCodeK right.exit right.id (right.base (by decide))
  have g := right.foot.trans (Foot.same sv mv)
  have dv := g.rows.descriptors du
  have ca := ReadyChild.afterRight (i := 1) ra (by decide) (by decide) dv g
  have cb := right.ready.move (span_of (by decide) (by decide)) dv (intact_same mv)
  have data : PairData sp s v l r a.1 b.1 := by
    refine ⟨g.stack.trans (f.stack.trans stack),fun p out => (g.out p out).trans (f.out p out),
      ca.batch,cb.batch,?_⟩
    have fit : b.1.es.length ≤ slots 3 := cb.done.fit
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 24 fit) _)
      (slot_before (by decide : 2 ≤ 3) (by decide : 3 < 4) (by decide))
  have queue := (child_queue_linkK (indexed_linkK (joined_linkK code).1).1).2
  rw [BitVec.add_assoc] at queue
  obtain ⟨z,k,run,price,res,input⟩ := root_from_childrenK queue (by rw [← BitVec.add_assoc]; exact sa) pv jump shape iv tbl dv data ca.done cb.done
  refine (Amt.steps (k1 := 4) (K := arrangeBill 1 m+3) ret le_rfl le_rfl ?_).mono
    (by omega) (fun _ _ _ _ _ p => p)
  exact Amt.steps (K := 0) run price price (Amt.pure ⟨res,input,paid⟩)

end C18ScheduleK

section C18Signer

/-- Yukon F1 (signer fallback cut 1; ours): the signer's schedule is a copy of the keygen's `scheduleK`; its two
outside words are the queue exit `beq x8,x6` to the selector's root scan (0x3428+504) and the order subroutine's call
of the selector's `CODE_sort` (0x3500).  The R-d header and R-b1 pad (`orderTail`) follow the copy. -/
def kwSign : KWords := ⟨0xa6640ee3#32, 6780#13, rfl, 0xda8ff0ef#32, 2094504#21, rfl⟩

def signerTail := scheduleK kwSign ++ (orderTail.take 71 ++ [0x3490006f#32])

theorem scheduleK_length (w : KWords) : (scheduleK w).length = 420 := rfl

theorem signerTail_length : signerTail.length = 492 := rfl

def signerTailOf (tail : List (BitVec 32)) := scheduleK kwSign ++ tail

theorem signerTailOf_length (tail : List (BitVec 32)) :
    (signerTailOf tail).length = 420 + tail.length := by
  simp [signerTailOf, scheduleK_length]

theorem signer_runsOf {im : Image} {sp : Nat} {tail : List (BitVec 32)}
    (hc : CodeAt im 0x3964 (signerTailOf tail)) (walk : WalkK im 0x39a0)
    (sort : CodeAt im 0x3500 CODE_sort) (shared : CodeAt im 0x3620 batchMatchCodeP5) : Runs im 0x3428 0x3964 sp :=
  schedule_runsK (w := kwSign) (Survive.Fold91.split_code hc).1
    (by rw [show (0x3964:Word)+60 = 0x39a0 from by decide]; exact walk)
    (by rw [show sortSiteK kwSign (0x3964+1472) = 0x3500 from by decide]; exact sort)
    (show (0x3964+488:Word)-1324 = 0x3428+504 by decide) shared

theorem signer_runs {im : Image} {sp : Nat} (hc : CodeAt im 0x3964 signerTail) (walk : WalkK im 0x39a0)
    (sort : CodeAt im 0x3500 CODE_sort) (shared : CodeAt im 0x3620 batchMatchCodeP5) : Runs im 0x3428 0x3964 sp :=
  signer_runsOf hc walk sort shared

end C18Signer

end C18

end Sr.TopE.Select.Fallback

end ShrincsGolfCandidate.S2769.Machine
