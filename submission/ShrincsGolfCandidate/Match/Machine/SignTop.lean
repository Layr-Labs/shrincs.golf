-- Modified 2026-12-18 (Yukon, signer S): the chains block runs at 0x20f8 in the lower search's old walk words (`PathsSpec`, `ChainsSpec`, `Proofs.chains`, `TailAt.chains`, `chains_at` from `Blocks.hw` and the lower search's link); the image tail is the paths block only (181 -> 89 words), the signer image 26,032 bytes (5,900 code words).
-- Modified 2026-12-18 (Yukon, signer C): signer 26400 bytes (F tables generated at start-up).
-- Modified 2026-12-18 (Yukon, signer B): the header runs at 0x19dc (in the words of the signer's former third sorter copy; `HeaderSpec`, `ChainsSpec`, `Proofs.header`, `TailAt.header`, `header_at` from `Blocks.hd` and `hdr_tail_at`); the twin search's sorter is the selector's at 0x3560 (`TwinsSpec`, `sort_site`); the image tail is paths and chains (250 -> 181 words), the signer image 26,556 bytes (5,959 code words).
-- Modified 2026-12-18 (Yukon, signer A): the signer's fallback is the keygen's schedule (`Sr.TopE.Select.Fallback.scheduleS`, generated at the top of this file from KeygenTopOk's section KeygenSchedule, 554 words, calling the selector's sorter at 0x3560) and the packer follows it at 0x4274 in the runtime prefix (`signerPrefix`, 632 words with three never-executed words, so 0x43ac and up keep their addresses; `parts_pack_at`); the image tail loses the packer (325 -> 250 words), the signer image is 26,832 bytes (6,028 code words).
-- Modified 2026-12-18 (Yukon, merge M5: stage 4's limb zeroing moved into the dead NOP pad at 0x15dc, on iwantaname21's PR 1027 (733dc9e1), with hashsmasher420's gen-in-holes machinery from PR 1017 (dff842df)): the packer is 75 words, so the tail is 325 words and the signer image 27,132 bytes; `close_sites` also takes stage 4's limb zeroing at 0x15dc (`zero`) for `pack_run`.
-- Modified 2026-12-18 (Yukon, packer tail in unused signer words on PR 1022): the packer leaves 85 of its words out of the image end: the final quad call and Horner group of stage 4 and stage 5 (56 words) are written over unused runtime words at 0x252c, path quads 1..5 with a jump (16 words) at 0x20b0, and path quads 6..8 with the chain loop and a jump (16 words) at 0x1c00 after the helpers; signer 6,194 -> 6,109 words, 27,496 -> 27,156 bytes; total 45,041 bytes.
-- Modified 2026-12-18 (Yukon, packer helpers in unused signer words on PR 1022): the packer's 65 helper words (unpack, pack_path_node, emit_pair, quad) leave the image end and are written over unused runtime words at 0x1afc; signer 6,259 -> 6,194 words, 27,756 -> 27,496 bytes.
-- Modified 2026-12-18 (Yukon, rank loop in dead words on PR 1021): the signer image is 27,756 bytes (start-up code in dead runtime words); `parts_batch_at` checks the hole condition for the batch block at 0x1c48 (`DpBoot.clear`).
-- Modified 2026-12-18 (Yukon, R1: packer route table): `HeaderSpec` takes `RouteTabAt` (from `Parts.Inputs`); the packer is 231 words, so the tail is 481 words and the signer image 28112 bytes.
-- Modified 2026-12-18 (Yukon, P7 = X1a + X1b on PR 1016, X1b part: fold table generator in the conversion pad): signer 28,492 bytes; RKursatV's FoldGen.tabCode (public PR 998, submission 61aa268a) moves from the signer end (0x75ec) to 0x156c.
-- Modified 2026-12-17 by ty-perbole. Link PR 1007’s 69-word header and rank scanner on PR 1008, moving the packer to 0x6e30.
-- Modified 2026-12-17 (Yukon, signer fold tables from PR 998's generator): the signer image is 1,584 bytes smaller than PR 1006's and its proved start-up 38,359 cycles shorter (fold tables from RKursatV's fold table generator (FoldGen.tabCode, public PR 998, submission 61aa268a)): sizes, cycle bound (62,813,203,362) and margins follow.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 signer): the signer image is 1,072 bytes smaller and its proved start-up 29,354 cycles shorter: sizes, cycle bound (62,813,212,367) and margins follow.
-- Modified 2026-12-16 by ty-perbole. Link the quad packer from Sikloon-btc PR 994 at 0x7174.
-- Modified 2026-12-16. Share conversion digits and place the signer NTT driver at 0x1604.
-- Modified 2026-12-16. Share the leaf initializers and embed the signer startup inside the vacated space.
-- Modified 2026-12-16. Share header reconstruction across 41 scanner calls and relocate the signer packer and startup by 80 words.
-- Modified 2026-12-16. Adapt prasincs PR 992 P2/P4 counted signer rows to the two-pass startup from PR 991. Keep the scan and row helpers in the boot region.
-- Modified 2026-12-16. Store three path parameters in one instruction and share their decoder.
-- Modified 2026-12-16. Combine Sikloon-btc PR 991 packed startup and verifier with zereraz PR 989 and prasincs PR 986 signer layout on PiHiker PR 984.
-- Modified 2026-12-16 (Yukon, link P1): never-executed sign nops filled with relocated code; base PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Restore 1050 table words through the aligned byte-index window.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Link the signer tail contiguously from reread through pack and prove the relocated transitions. Tighten the window after the twins routine and relink the out-of-line blocks. Close the unused search, retry and grid reservations. Share the exhaustion jump and link the refill exit directly to the route entry. Use the compact read-only data layout. Use the shortened NTT section size. Use the new symmetric table size. Use 42 reserved signer words for the new digit decoder.
-- Modified 2026-12-16 (Yukon, packed data): signer size 35,888 bytes and cycle bound 62,813,213,245 (the unpacking stage adds 81,414 cycles).
-- Modified 2026-12-16 (Yukon, two unpack passes): signer image size and cycle constants for the 4,384-byte data segment and the two-pass stage.
import ShrincsGolfCandidate.Match.Machine.RvsPrepare
import ShrincsGolfCandidate.Match.Machine.RvsOwner
import ShrincsGolfCandidate.Match.Machine.RvsCarry
import ShrincsGolfCandidate.Match.Machine.RvsPack
import ShrincsGolfCandidate.Match.Machine.SignTopStrip
import ShrincsGolfCandidate.Match.Machine.HtSignStep
import ShrincsGolfCandidate.Match.Machine.FtsSign
import ShrincsGolfCandidate.Match.Machine.SparseTree
import ShrincsGolfCandidate.Match.ProgramSearchDefs

/-! # Signer fallback on the keygen schedule (Yukon, signer A; kept in SignTop.lean so the file count does not grow)

The signer's fallback schedule at 0x39cc is the keygen's `scheduleK` (554 words instead of the 632 of
`schedule`).  Only two of its words leave it: the root `beq x8,x6` (schedule+948, to `base+504` = 0x3680) and
the sorter call `jal x1` (schedule+2148, to the selector's sorter at `base+216` = 0x3560); both are re-encoded
for the signer's distance (1,348 bytes instead of the keygen's 800).  The lemmas below are those of
`section KeygenSchedule` with those two words and the constants that depend on them changed. -/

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

section SignerScheduleS
open Retry.Left (storedPairs stored_get stored_distinct stored_row stored_mark)
variable {a b : Top.Child} {tl tr : Bool} {w leave : BitVec 32} {F : List PEnt} {base sp : Word}
  {A B : PSt} {nx : Nat} {y : Nat} {U J : List Nat} {remaining : Nat} {pairs : List (Nat × Nat)} {z : Nat}

/-- The sorter entry reached by the signer call `jal x1,-3280` at `p+52`. -/
def sortSiteS (p : Word) : Word := p + 52 + signExtend21 (2093872#21)

def orderCodeS : List (BitVec 32) := [
  0x0084ea83#32,0x0184ec83#32,0x0204bb03#32,
  0x004ad313#32,0x00331313#32,0x00a30bb7#32,0x006b8bb3#32,
  0x00f00537#32,0x00f295b7#32,0x000a8693#32,0x00000893#32,0x00f52a37#32,0x00000c13#32,
  0xb30ff0ef#32] ++ batchUsableCode ++ [0x000d8067#32]

theorem order_lengthS : orderCodeS.length = 30 := rfl

shrincs_block orderLoadS := symRun {} (orderCodeS.take 3) 0x1000#64 3

shrincs_block orderSetupS := symRun {} ((orderCodeS.drop 3).take 10) 0x1000#64 10

theorem order_loadS (hc : CodeAt im pc orderCodeS) (hp : s.pc = pc)
    (hi : i < 824) (row : s.getReg .x9 = W (stateAddr i))
    (ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = eb)
    (cnt : countAt s (stateAddr i) = n)
    (last : s.getMem (W (stateAddr i+32)) = W (candidates eb+8*j)) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pc+12 ∧ RegsPreserved [.x21,.x22,.x25] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x21 = W eb ∧
      t.getReg .x25 = W n ∧ t.getReg .x22 = W (candidates eb+8*j) := by
  have link : CodeAt im pc (orderCodeS.take 3) := by
    simpa using CodeAt.sub hc 0 3 (by decide)
  have run := symRun_reloc orderLoadS rfl link s hp (by
    simp only [Result.obligs,orderLoadS.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  refine ⟨_,run,bv_reloc_pc0 pc 12,SymState.regsPreserved rfl s _,fun _ => rfl,?_,?_,?_⟩
  all_goals
    simp only [SymState.toState_getReg,orderLoadS.res,RegFile.get,E.eval,BinOp.eval,row,W,
      bv_ofNat_add (stateAddr i) 8,bv_ofNat_add (stateAddr i) 24,bv_ofNat_add (stateAddr i) 32]
  · rw [← ptr]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord,W]
  · rw [← cnt,countAt]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord]
  · exact last

theorem order_setupS (hc : CodeAt im pc orderCodeS) (hp : s.pc = pc+12)
    (ptr : s.getReg .x21 = W eb) (hi : eb < MEMORY_BYTES) :
    ∃ t, Steps im s 11 11 t ∧ t.pc = sortSiteS pc ∧ RegsPreserved orderClob s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x1 &&& ~~~1#64 = pc+56 ∧
      t.getReg .x10 = 0xf00000 ∧ t.getReg .x11 = 0xf29000 ∧
      t.getReg .x13 = W eb ∧ t.getReg .x17 = 0 ∧ t.getReg .x20 = 0xf52000 ∧
      t.getReg .x23 = W (candidates eb) ∧ t.getReg .x24 = 0 := by
  have step := symRun_reloc orderSetupS rfl (CodeAt.sub hc 3 10 (by decide)) s hp trivial
  let v := orderSetupS.res.st.toState s (orderSetupS.res.pc.eval s + ((pc+12)-4096#64))
  have pv : v.pc = pc+52 := bv_reloc_off pc 12 4136 52 rfl
  have go := Steps.of_jal_ra (off := 2093872) ((CodeAt.fetch_at hc 13 0xb30ff0ef#32 rfl v pv).trans rfl)
  refine ⟨_,step.trans go,?_,?_,fun _ => rfl,?_,rfl,rfl,ptr,rfl,rfl,?_,rfl⟩
  · change v.pc + signExtend21 2093872 = _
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

theorem order_returnS (hc : CodeAt im pc orderCodeS) (hp : s.pc = pc+56+60) :
    Steps im s 1 1 (s.setPC (s.getReg .x27 &&& ~~~1#64)) := by
  have hf : fetch im s = some (.base (.JALR .x0 .x27 0)) :=
    (CodeAt.fetch_at hc 29 0x000d8067#32 rfl s (by rw [hp,BitVec.add_assoc]; rfl)).trans rfl
  have hs : ordinaryStep s (.base (.JALR .x0 .x27 0)) =
      some (s.setPC (s.getReg .x27 &&& ~~~1#64)) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,signExtend12]
  exact Steps.step hf hs (Steps.refl _)

theorem order_runS (hc : CodeAt im pc orderCodeS) (sa : CodeAt im (sortSiteS (pc)) CODE_sort) (hp : s.pc = pc)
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
  obtain ⟨u,load,pu,gu,mu,ptr,cnt,idx⟩ := order_loadS hc hp hi row h.ptr h.count last
  obtain ⟨w,setup,pw,gw,mw,ra,a,b,slab,flag,dst,base,empty⟩ :=
    order_setupS hc pu ptr (by omega)
  have mem (p : Word) : w.getMem p = s.getMem p := (mw _).trans (mu _)
  let F := es.mapIdx (record tip)
  have lf : F.length = es.length := by simp [F]
  have geo : Geo 0xf00000 0xf29000 (d3.entry i) F.length :=
    ⟨by decide,by decide,al,by omega,by omega,by omega,.inl (by omega),.inr (by omega),.inr (by omega)⟩
  have scan : UsableLayout (candidates (d3.entry i)) 0xf52000 (d3.entry i) J.length F.length :=
    ⟨ca,by decide,al,by omega,by omega,by omega,.inr (by omega),.inl (by omega),.inr (by omega)⟩
  have data := h.data.move (t := w) (fun _ _ _ => mem _)
  have sort : CodeAt im (sortSiteS pc) CODE_sort := sa
  have usable : CodeAt im (pc+56) batchUsableCode := CodeAt.sub hc 14 15 (by decide)
  obtain ⟨z,k,run,price,pz,_,head,stop,ents,upper,chain,gz,mz,ix⟩ :=
    batch_sort_usable_run sort usable (es := F) J geo scan (.inl cu) (.inl (by omega))
      (by omega) nd (by rwa [lf]) pw ra (by rw [lf,gw _ (by decide),cnt]) a b slab flag
      data.1 data.2 ((gw _ (by decide)).trans idx) base ((gw _ (by decide)).trans ptr)
      dst empty (fun j hj => (mem _).trans (src j hj))
  have exit := order_returnS hc pz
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

/-- Both `jal x27` calls reach `orderCodeS` at `+1236` (it follows `upCodeS` at the end of `scheduleS`);
the second call returns to the parent block that follows it. -/
def arrangeCodeS : List (BitVec 32) := [
  0x00741493#32,0x012484b3#32,0x4cc00def#32,
  0x0084e203#32,0x000c0193#32,0x04048493#32,0x4bc00def#32] ++ [
  0x0084e503#32,0x00020a93#32,0x00018c13#32,0x00641493#32,0x012484b3#32,
  0x00f525b7#32,0x00100893#32,0x00c4e303#32,0x0044e383#32,0x00339393#32,
  0x007303b3#32] ++ clearCode

theorem arrange_lengthS : arrangeCodeS.length = 21 := rfl

/-- `orderCodeS` at `p` and the shared sorter at its call target. -/
def OrderAtS (im : Image) (p : Word) : Prop := CodeAt im p orderCodeS ∧ CodeAt im (sortSiteS p) CODE_sort

shrincs_block toFirstS := symRun {} (arrangeCodeS.take 2) 0x1000#64 2

shrincs_block toSecondS := symRun {} ((arrangeCodeS.drop 3).take 3) 0x1000#64 3

shrincs_block toParentS := symRun {} ((arrangeCodeS.drop 7).take 7) 0x1000#64 7

shrincs_block limitsS := symRun {} ((arrangeCodeS.drop 14).take 4) 0x1000#64 4

theorem to_firstS (hc : CodeAt im pc arrangeCodeS) (hp : s.pc = pc)
    (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc+8 ∧ RegsPreserved [.x9] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x9 = W (stateAddr (2*i)) := by
  have link : CodeAt im pc (arrangeCodeS.take 2) := by simpa using CodeAt.sub hc 0 2 (by decide)
  refine ⟨_,symRun_reloc toFirstS rfl link s hp trivial,bv_reloc_pc0 pc 8,
    SymState.regsPreserved rfl s _,fun _ => rfl,?_⟩
  change (s.getReg .x8 <<< 7) + s.getReg .x18 = _
  rw [id,tbl,BitVec.add_comm]
  unfold W stateAddr
  rw [← bv_ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq]; omega

theorem to_secondS (hc : CodeAt im pc arrangeCodeS) (hp : s.pc = pc+12)
    (hi : i < 412) (row : s.getReg .x9 = W (stateAddr (2*i)))
    (ptr : (extractWord32 (s.getMem (W (stateAddr (2*i)+8))) 0).toNat = d3.entry (2*i)) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pc+24 ∧ RegsPreserved [.x3,.x4,.x9] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x9 = W (stateAddr (2*i+1)) ∧
      t.getReg .x4 = W (d3.entry (2*i)) ∧ t.getReg .x3 = s.getReg .x24 := by
  have run := symRun_reloc toSecondS rfl (CodeAt.sub hc 3 3 (by decide)) s hp (by
    simp only [Result.obligs,toSecondS.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  refine ⟨_,run,bv_reloc_off pc 12 4108 24 rfl,SymState.regsPreserved rfl s _,
    fun _ => rfl,?_,?_,rfl⟩
  · change s.getReg .x9 + 64#64 = _
    rw [row,W,bv_ofNat_add (stateAddr (2*i)) 64]
    congr 1
  · simp only [SymState.toState_getReg,toSecondS.res,RegFile.get,E.eval,BinOp.eval,row,W,
      bv_ofNat_add (stateAddr (2*i)) 8]
    rw [← ptr]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord,W]

theorem call_orderS (hc : CodeAt im pc arrangeCodeS) (sa : OrderAtS im (pc+1236)) (hp : s.pc = pc+8 ∨ s.pc = pc+24)
    {U : List Nat} (il : 2 ≤ i) (hi : i < 824) (small : d3.capacity i ≤ 10260)
    (row : s.getReg .x9 = W (stateAddr i)) (h : Waiting s i (d3.capacity i) tl es U) :
    ∃ t n, Steps im s n n t ∧ n ≤ sortBill i ∧ t.pc = s.pc+4 ∧
      RegsPreserved (.x27 :: orderRegs) s t ∧
      MemEqOutside (orderWrites i es.length) s t ∧ Ordered t i tl es U := by
  have call : ∃ off : BitVec 21, fetch im s = some (.base (.JAL .x27 off)) ∧
      s.pc + signExtend21 off = pc+1236 := by
    rcases hp with h|h
    · exact ⟨1228,(CodeAt.fetch_at hc 2 _ rfl s h).trans rfl,by rw [h,BitVec.add_assoc]; rfl⟩
    · exact ⟨1212,(CodeAt.fetch_at hc 6 _ rfl s h).trans rfl,by rw [h,BitVec.add_assoc]; rfl⟩
  obtain ⟨off,hf,target⟩ := call
  let v := (s.setReg .x27 (s.pc+4)).setPC (pc+1236)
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
  have link : CodeAt im (pc+1236) orderCodeS := sa.1
  obtain ⟨t,n,sort,price,pt,g,m,o⟩ :=
    order_runS link sa.2 (s := v) rfl il hi small row (h.same (fun _ => rfl))
  have gv : RegsPreserved [.x27] s v := setReg_regsPreserved (clob := [.x27]) (rd := .x27) (by decide) s (s.pc+4)
  exact ⟨t,_,run.trans sort,by unfold sortBill; omega,pt.trans ret,
    gv.trans g (by decide) (by decide),fun p out => m p out,o⟩

theorem to_parentS (hc : CodeAt im pc arrangeCodeS) (hp : s.pc = pc+28)
    (hi : i < 412) (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (row : s.getReg .x9 = W (stateAddr (2*i+1)))
    (ptr : (extractWord32 (s.getMem (W (stateAddr (2*i+1)+8))) 0).toNat = d3.entry (2*i+1)) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = pc+56 ∧ RegsPreserved [.x9,.x10,.x11,.x17,.x21,.x24] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ Here t i ∧
      t.getReg .x10 = W (d3.entry (2*i+1)) ∧ t.getReg .x11 = 0xf52000 ∧
      t.getReg .x17 = 1 ∧ t.getReg .x21 = s.getReg .x4 ∧ t.getReg .x24 = s.getReg .x3 := by
  let v := s
  have pv : v.pc = pc+28 := hp
  have vr : v.getReg .x9 = W (stateAddr (2*i+1)) := row
  have run := symRun_reloc toParentS rfl (CodeAt.sub hc 7 7 (by decide)) v pv (by
    simp only [Result.obligs,toParentS.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,vr,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  have g : RegsPreserved [.x9,.x10,.x11,.x17,.x21,.x24] v
      (toParentS.res.st.toState v (toParentS.res.pc.eval v + ((pc+28)-4096#64))) :=
    SymState.regsPreserved rfl v _
  refine ⟨_,run,bv_reloc_off pc 28 4124 56 rfl,fun r h => (g r h).trans (by cases r <;> rfl),fun _ => rfl,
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

theorem clear_parentS (hc : CodeAt im pc arrangeCodeS) (hp : s.pc = pc+56)
    {bucket : Nat} (hm : 0 < m) (ba : bucket%8 = 0) (be : bucket+8*m ≤ MEMORY_BYTES)
    (row : Packed.RowAt s (stateAddr i) m bucket) (base : s.getReg .x9 = W (stateAddr i)) :
    ∃ t, Steps im s (4+3*m) (4+3*m) t ∧ t.pc = pc+84 ∧ RegsPreserved [.x6,.x7] s t ∧
      (∀ j < m, t.getMem (W (bucket+8*j)) = 0) ∧
      MemEqOutside [(bucket,bucket+8*m)] s t := by
  have ha := row.align
  have hb := row.bound
  have setup := symRun_reloc limitsS rfl (CodeAt.sub hc 14 4 (by decide)) s hp (by
    simp only [Result.obligs,limitsS.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base,W,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let v := limitsS.res.st.toState s (limitsS.res.pc.eval s + ((pc+56)-4096#64))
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

theorem order_bothS (hc : CodeAt im pc arrangeCodeS) (sa : OrderAtS im (pc+1236)) (hp : s.pc = pc)
    (il : 1 ≤ i) (hi : i < 412) (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (left : Waiting s (2*i) (d3.capacity (2*i)) tl a.1.es a.2.2)
    (right : Waiting s (2*i+1) (d3.capacity (2*i+1)) tr b.1.es b.2.2)
    (sep : d3.entry (2*i)+24*a.1.es.length ≤ d3.entry (2*i+1))
    (lc : d3.capacity (2*i) ≤ 10260) (rc : d3.capacity (2*i+1) ≤ 10260) :
    ∃ t n, Steps im s n n t ∧ n ≤ sortBill (2*i)+sortBill (2*i+1)+5 ∧ t.pc = pc+28 ∧
      RegsPreserved pairRegs s t ∧ MemEqOutside (pairWrites i a.1.es.length b.1.es.length) s t ∧
      TwoLists t i tl tr a b := by
  obtain ⟨u,first,pu,gu,mu,ru⟩ := to_firstS hc hp id tbl
  obtain ⟨v,n,ls,ln,pv,gv,mv,lv⟩ :=
    call_orderS hc sa (.inl pu) (by omega) (by omega) lc ru (left.same mu)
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
    to_secondS hc pv hi ((gv _ (by decide)).trans ru) (by rw [W,ptr]; exact left.ptr)
  have wr := right.after_order (b := b) (by omega) (by omega) (by omega) sep msv
  obtain ⟨t,k,rs,rn,pt,gt,mt,rt⟩ :=
    call_orderS hc sa (.inr pw) (by omega) (by omega) rc rw (wr.same mw)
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

theorem TwoLists.finishS (hc : CodeAt im pc arrangeCodeS) (hp : s.pc = pc+28)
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
  obtain ⟨u,prep,pu,gu,mu,here,slab,scan,side,base,head⟩ := to_parentS hc hp hi id tbl h.row ptr
  obtain ⟨t,run,pt,gt,clear,mt⟩ := clear_parentS hc pu g.positive g.align (by omega)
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

theorem arrange_runS (hc : CodeAt im pc arrangeCodeS) (sa : OrderAtS im (pc+1236)) (hp : s.pc = pc)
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
    order_bothS (a := a) (b := b) hc sa hp il hi id tbl left right sep lc rc
  have eq := pair_rows g mu
  obtain ⟨t,fin,pt,gt,mt,ready⟩ :=
    lists.finishS hc pu g ((gu _ (by decide)).trans id) ((gu _ (by decide)).trans tbl)
      (by rw [W,eq _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]; exact right.ptr)
      (row_move hi row eq)
  refine ⟨t,_,run.trans fin,by unfold arrangeBill; omega,pt,
    gu.trans gt (fun _ h => h) (fun _ h => h),?_,ready⟩
  intro p out
  exact (mt p (by simpa only [List.mem_singleton,forall_eq] using out _ (List.mem_cons_self ..))).trans
    (mu p (fun r hr => out r (List.mem_cons_of_mem _ hr)))

/-- The glue after `arrangeCodeS` is `addi x6,x0,1; beq x8,x6,root` (to the root input at 0x3680 in the
signer); the parameter is unused. -/
def queueCodeS (_w : BitVec 32) :=
  arrangeCodeS ++ [0x00100313#32,0x906400e3#32] ++ batchBuildCode

theorem queue_lengthS (w : BitVec 32) : (queueCodeS w).length = 61 := rfl

theorem queue_arrangeS (hc : CodeAt im pc (queueCodeS w)) : CodeAt im pc arrangeCodeS := by
  rw [← BitVec.add_zero pc]
  exact CodeAt.sub hc 0 21 (by change _ ≤ 61; decide)

shrincs_block queueChoiceS := symRun {} [0x00100313#32,0x906400e3#32] 0x1000#64 2

theorem Arranged.branchS (hc : CodeAt im pc (queueCodeS w)) (hp : s.pc = pc+84)
    (h : Arranged s i m tl tr a b) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if i = 1 then 2308#64 + (pc+84-4096#64) else pc+92) ∧
      RegsPreserved [.x6] s t ∧ (∀ p, t.getMem p = s.getMem p) ∧ Arranged t i m tl tr a b := by
  have link : CodeAt im (pc+84) [0x00100313#32,0x906400e3#32] :=
    CodeAt.sub hc 21 2 (by change _ ≤ 61; decide)
  have run := symRun_reloc queueChoiceS rfl link s hp trivial
  let t := queueChoiceS.res.st.toState s (queueChoiceS.res.pc.eval s + ((pc+84)-4096#64))
  have g : RegsPreserved [.x6] s t := SymState.regsPreserved rfl s _
  refine ⟨t,run,?_,g,fun _ => rfl,h.bounds,⟨h.here.id,h.here.row,h.here.base⟩,
    row_move h.bounds.high h.row (fun _ _ _ => rfl),h.left.move (fun _ _ _ => rfl),
    h.right.congr (fun _ _ _ => rfl),h.distinct,h.valid,h.slab,h.scan,h.side,h.last,h.base,
    h.head,fun j hj => h.indices j hj,fun j hj => h.clear j hj⟩
  change (if s.getReg .x8 == 1#64 then 2308#64 else 4104#64) + (pc+84-4096#64) = _
  have hi := h.bounds.high
  have eq : s.getReg .x8 = 1#64 ↔ i = 1 := by
    rw [h.here.id,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega)]
    rfl
  by_cases one : i = 1
  · rw [if_pos one,if_pos (by simp [eq,one])]
  · rw [if_neg one,if_neg (by simp [eq,one])]
    exact bv_reloc_off pc 84 4104 92 rfl

/-- The taken `beq` of the queue glue (at `pc+88`, offset -1792) reaches `target`. -/
def MatchJumpS (pc target : Word) (_w : BitVec 32) :=
  2308#64 + (pc+84-4096#64) = target

theorem Arranged.match_jumpS {target : Word} (hc : CodeAt im pc (queueCodeS w))
    (jump : MatchJumpS pc target w) (hp : s.pc = pc+84)
    (h : Arranged s 1 m false false a b) :
    ∃ t, Steps im s 2 2 t ∧ RegsPreserved [.x6] s t ∧ (∀ p, t.getMem p = s.getMem p) ∧
      Top.RootInputAt target d3 m 0xf52000 a.1 b.1 a.2.2 b.2.2 t := by
  obtain ⟨u,run,pu,gu,mu,hu⟩ := h.branchS hc hp
  rw [if_pos rfl] at pu
  exact ⟨u,run,fun r h => gu r h,mu,hu.root (pu.trans jump) (fun _ _ => rfl) (fun _ => rfl)⟩

theorem Arranged.interiorS (hc : CodeAt im pc (queueCodeS w)) (hp : s.pc = pc+84)
    (il : 2 ≤ i) (h : Arranged s i m tl tr a b) (wf : Wf r b.1) :
    ∃ t, Steps im s (2+(38*b.2.2.length+1)) (2+(53*b.2.2.length+1)) t ∧
      t.pc = pc+244 ∧ RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      Queued t i m tl tr a b := by
  obtain ⟨u,run,pu,gu,mu,hu⟩ := h.branchS hc hp
  rw [if_neg (by omega)] at pu
  have link : CodeAt im (pc+92) batchBuildCode :=
    CodeAt.sub hc 23 38 (by change _ ≤ 61; decide)
  obtain ⟨t,build,pt,gt,mt,done⟩ := hu.build link pu wf
  rw [BitVec.add_assoc] at pt
  exact ⟨_,run.trans build,pt,gu.trans gt (by decide) (fun _ h => h),
    fun p out => (mt p out).trans (mu p),done⟩

/-- The glue after `childCode` is `addi x6,x0,412; bgeu x8,x6,upCodeS` (the tip return); the `leave`
parameter is unused. -/
def childQueueCodeS (_leave root : BitVec 32) :=
  childCode ++ [0x19c00313#32,0x46647e63#32] ++ queueCodeS root

theorem child_queue_lengthS (leave root : BitVec 32) :
    (childQueueCodeS leave root).length = 261 := rfl

theorem child_queue_linkS (hc : CodeAt im pc (childQueueCodeS leave w)) :
    CodeAt im pc childCode ∧ CodeAt im (pc+800) (queueCodeS w) := by
  constructor
  · rw [← BitVec.add_zero pc]; exact CodeAt.sub hc 0 198 (by change _ ≤ 261; decide)
  · exact CodeAt.sub hc 200 61 (by change _ ≤ 261; decide)

shrincs_block tipRouteS := symRun {} [0x19c00313#32,0x46647e63#32] 0x1000#64 2

theorem child_routeS (hc : CodeAt im pc (childQueueCodeS leave w)) (hp : s.pc = pc+792)
    (id : s.getReg .x8 = W i) (hi : i < 824) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if i < 412 then pc+800 else pc+1944) ∧
      RegsPreserved [.x6] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  refine ⟨_,symRun_reloc tipRouteS rfl (CodeAt.sub hc 198 2 (by change _ ≤ 261; decide)) s hp trivial,
    ?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if !(s.getReg .x8).ult 412#64 then 5248#64 else 4104#64) + (pc+792-4096#64) = _
  have lt : (s.getReg .x8).ult 412#64 = true ↔ i < 412 := by
    simp [id,W,BitVec.ult]; omega
  by_cases h : i < 412
  · rw [if_neg (by simp [lt.mpr h]),if_pos h]; exact bv_reloc_off pc 792 4104 800 rfl
  · rw [if_pos (by simpa using mt lt.mp h),if_neg h]; exact bv_reloc_off pc 792 5248 1944 rfl

theorem join_routeS (hc : CodeAt im pc (childQueueCodeS leave w)) (hp : s.pc = pc+708)
    (id : s.getReg .x8 = W i) (hi : i < 412) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = pc+800 ∧
      RegsPreserved [.x6] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨u,first,pu,gu,mu⟩ := child_dispatch (child_queue_linkS hc).1 hp id (by omega)
  rw [if_pos hi] at pu
  obtain ⟨t,last,pt,gt,mt⟩ := child_routeS hc pu ((gu _ (by decide)).trans id) (by omega)
  rw [if_pos hi] at pt
  exact ⟨t,first.trans last,pt,gu.trans gt (by decide) (by decide),fun p => (mt p).trans (mu p)⟩

theorem queue_runS (hc : CodeAt im pc (queueCodeS w)) (sa : OrderAtS im (pc+1236)) (hp : s.pc = pc)
    (il : 2 ≤ i) (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (left : Waiting s (2*i) (d3.capacity (2*i)) tl a.1.es a.2.2)
    (right : Waiting s (2*i+1) (d3.capacity (2*i+1)) tr b.1.es b.2.2)
    (sep : d3.entry (2*i)+24*a.1.es.length ≤ d3.entry (2*i+1))
    (lc : Room l) (rc : Room r) (wf : Wf r b.1) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧ c ≤ arrangeBill i m+53*b.2.2.length+3 ∧
      t.pc = pc+244 ∧ RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      Queued t i m tl tr a b := by
  obtain ⟨lo,hi,_,md,row,_,_,lr,rr⟩ := rows
  obtain ⟨u,n,run,price,pu,gu,mu,arr⟩ :=
    arrange_runS (a := a) (b := b) (queue_arrangeS hc) sa hp lo hi md id tbl row left right sep
      (lr.cap.trans_le lc.cap) (rr.cap.trans_le rc.cap)
  obtain ⟨t,build,pt,gt,mt,res⟩ := arr.interiorS hc pu il wf
  exact ⟨t,_,_,run.trans build,by omega,by omega,pt,
    gu.trans gt (fun _ h => h) (fun _ h => h),mu.trans mt,res⟩

theorem Filled.queue_taggedS (hc : CodeAt im pc (childQueueCodeS leave w)) (sa : OrderAtS im (pc+800+1236)) (hp : s.pc = pc+708)
    (h : Filled orig s i m cap es F a b) (il : 2 ≤ i)
    (rows : Rows d3.top orig ys (.join m cap l r) i k x)
    (fit : a.1.es.length ≤ (if 2*i < 412 then 2 else 1)*d3.capacity (2*i))
    (lc : Room l) (rc : Room r) (wf : Wf r b.1)
    (left : Waiting s (2*i) (d3.capacity (2*i)) tl a.1.es a.2.2)
    (right : Waiting s (2*i+1) (d3.capacity (2*i+1)) tr b.1.es b.2.2) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧ c ≤ arrangeBill i m+53*b.2.2.length+7 ∧
      t.pc = pc+1044 ∧ RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      ForMarks t i m cap es.length F a b ∧ Queued t i m tl tr a b := by
  have hi : i < 412 := rows.2.1
  obtain ⟨step,post⟩ := h.post
  obtain ⟨u,go,pu,gu,mu⟩ := join_routeS hc hp post.ctx.id hi
  have frame : RowFrame d3.top s u := ⟨fun _ _ _ _ _ => mu _,fun _ _ _ => mu _⟩
  have ru := frame.rows ((post.keep.inputs il hi).rows rows)
  obtain ⟨t,n,c,run,price,le,pt,gt,mt,done⟩ :=
    queue_runS (a := a) (b := b) (child_queue_linkS hc).2 sa pu il ((gu _ (by decide)).trans post.ctx.id)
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

theorem Filled.queueS (hc : CodeAt im pc (childQueueCodeS leave w)) (sa : OrderAtS im (pc+800+1236)) (hp : s.pc = pc+708)
    (h : Filled orig s i m cap es F a b) (il : 2 ≤ i)
    (rows : Rows d3.top orig ys (.join m cap l r) i k x)
    (fit : a.1.es.length ≤ (if 2*i < 412 then 2 else 1)*d3.capacity (2*i))
    (lc : Room l) (rc : Room r) (wf : Wf r b.1) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧ c ≤ arrangeBill i m+53*b.2.2.length+7 ∧
      t.pc = pc+1044 ∧ RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      ForMarks t i m cap es.length F a b := by
  obtain ⟨_,left⟩ := h.left
  obtain ⟨_,right⟩ := h.right
  obtain ⟨t,n,c,run,le,price,pt,gt,mem,done,_⟩ :=
    h.queue_taggedS hc sa hp il rows fit lc rc wf left right
  exact ⟨t,n,c,run,le,price,pt,gt,mem,done⟩

theorem root_from_childrenS (hc : CodeAt im pc (queueCodeS w)) (sa : OrderAtS im (pc+1236)) (hp : s.pc = pc)
    (jump : MatchJumpS pc (base+504) w) (shape : htShape 3 = .join m n l r)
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
    arrange_runS (a := a) (b := b) (queue_arrangeS hc) sa hp lo hi md id tbl row left right sep
      (lr.cap.trans_le lc.cap) (rr.cap.trans_le rc.cap)
  obtain ⟨t,go,gt,mt,ready⟩ := arr.match_jumpS hc jump pu
  obtain ⟨mem,rows,below⟩ := root_frame arr.bounds data.next
    (t := t) (fun p out => (mt p).trans (mu p out))
  exact ⟨_,_,run.trans go,by omega,⟨(gt _ (by decide)).trans ((gu _ (by decide)).trans data.stack),
    data.mem.trans mem,root_batch data.left (by decide) rows below (fun _ => ready.leftData),
    root_batch data.right (by decide) rows below (fun _ => ready.rightData),data.next⟩,ready⟩

def indexedCodeS (leave root : BitVec 32) := childQueueCodeS leave root ++ tablesCode

theorem indexed_lengthS (leave root : BitVec 32) : (indexedCodeS leave root).length = 300 := rfl

theorem indexed_linkS (hc : CodeAt im pc (indexedCodeS leave w)) :
    CodeAt im pc (childQueueCodeS leave w) ∧ CodeAt im (pc+1044) tablesCode :=
  Survive.Fold91.split_code hc

theorem Filled.index_taggedS (hc : CodeAt im pc (indexedCodeS leave w)) (sa : OrderAtS im (pc+800+1236)) (hp : s.pc = pc+708)
    (h : Filled orig s i m cap es F a b) (il : 2 ≤ i)
    (rows : Rows d3.top orig ys (.join m cap l r) i k x)
    (fit : a.1.es.length ≤ (if 2*i < 412 then 2 else 1)*d3.capacity (2*i))
    (smallL : a.2.1 ≤ a.1.es.length) (smallR : b.2.1 ≤ b.1.es.length)
    (room : Room (.join m cap l r)) (wf : Wf r b.1)
    (left : Waiting s (2*i) (d3.capacity (2*i)) tl a.1.es a.2.2)
    (right : Waiting s (2*i+1) (d3.capacity (2*i+1)) tr b.1.es b.2.2) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧
      c ≤ arrangeBill i m+53*b.2.2.length+7+tableBill a b F ∧ t.pc = pc+1200 ∧
      RegsPreserved (pairRegs ++ tableRegs) s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length ++ tableArea b) s t ∧
      Indexed t i m cap es.length F a b ∧ Queued t i m tl tr a b := by
  obtain ⟨bound,lc,rc⟩ := room
  have hi : i < 412 := rows.2.1
  obtain ⟨child,table⟩ := indexed_linkS hc
  obtain ⟨u,n,c,first,le,price,pu,gu,mu,marks,q⟩ :=
    h.queue_taggedS child sa hp il rows fit lc rc wf left right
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

theorem Filled.indexS (hc : CodeAt im pc (indexedCodeS leave w)) (sa : OrderAtS im (pc+800+1236)) (hp : s.pc = pc+708)
    (h : Filled orig s i m cap es F a b) (il : 2 ≤ i)
    (rows : Rows d3.top orig ys (.join m cap l r) i k x)
    (fit : a.1.es.length ≤ (if 2*i < 412 then 2 else 1)*d3.capacity (2*i))
    (smallL : a.2.1 ≤ a.1.es.length) (smallR : b.2.1 ≤ b.1.es.length)
    (room : Room (.join m cap l r)) (wf : Wf r b.1) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧
      c ≤ arrangeBill i m+53*b.2.2.length+7+tableBill a b F ∧ t.pc = pc+1200 ∧
      RegsPreserved (pairRegs ++ tableRegs) s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length ++ tableArea b) s t ∧
      Indexed t i m cap es.length F a b := by
  obtain ⟨_,left⟩ := h.left
  obtain ⟨_,right⟩ := h.right
  obtain ⟨t,n,c,run,le,price,pt,gt,mem,done,_⟩ :=
    h.index_taggedS hc sa hp il rows fit smallL smallR room wf left right
  exact ⟨t,n,c,run,le,price,pt,gt,mem,done⟩

def joinedCodeS (leave root : BitVec 32) := indexedCodeS leave root ++ useCode

theorem joined_lengthS (leave root : BitVec 32) : (joinedCodeS leave root).length = 486 := rfl

theorem joined_linkS (hc : CodeAt im pc (joinedCodeS leave w)) :
    CodeAt im pc (indexedCodeS leave w) ∧ CodeAt im (pc+1200) useCode :=
  Survive.Fold91.split_code hc

theorem Filled.readyS (hc : CodeAt im pc (indexedCodeS leave w)) (sa : OrderAtS im (pc+800+1236)) (hp : s.pc = pc+708)
    (h : Filled orig s i m cap es F a b) (il : 2 ≤ i)
    (rows : Rows d3.top orig ys (.join m cap l r) i k x)
    (loc : Located 3 (.join m cap l r) i k x)
    (fit : a.1.es.length ≤ (if 2*i < 412 then 2 else 1)*d3.capacity (2*i))
    (smallL : a.2.1 ≤ a.1.es.length) (smallR : b.2.1 ≤ b.1.es.length)
    (room : Room (.join m cap l r)) (wl : Wf l a.1) (wr : Wf r b.1)
    (ba : Batch orig l (2*i) a.1) (bb : Batch orig r (2*i+1) b.1) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧
      c ≤ arrangeBill i m+53*b.2.2.length+7+tableBill a b F ∧ t.pc = pc+1200 ∧
      t.getReg .x2 = orig.getReg .x2 ∧ MemEqOutside (indexWrites i m a b) s t ∧
      RowInputs t i m cap k x es.length F a b ∧ Queued t i m (isLeaf l) (isLeaf r) a b := by
  obtain ⟨step,post⟩ := h.post
  obtain ⟨_,left⟩ := h.left
  obtain ⟨_,right⟩ := h.right
  obtain ⟨t,n,c,run,le,price,pt,gt,mem,index,queued⟩ :=
    h.index_taggedS hc sa hp il rows fit smallL smallR room wr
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

theorem join_child_countedS {A B : PSt} {pairs : List (Nat × Nat)}
    (hc : CodeAt im pc (joinedCodeS leave w)) (sa : OrderAtS im (pc+800+1236))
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
      (joinBill i m cap es.length st a b) fun t z _ calls =>
        calls+es.length ≤ 2*cap ∧ (∃ out, z.1 = .join out a.1 b.1 st pairs) ∧
        t.pc = pc+1944 ∧ t.getReg .x2 = s.getReg .x2 ∧ Here t i ∧ d3.top.Descriptors t ys ∧
        fullCount t i = z.2.1 ∧ Completed t i (.join es A B st pairs) z ∧ Batch t (.join m cap l r) i z.1 ∧
        MemEqOutside (joinWrites i m cap es.length a b) s t := by
  obtain ⟨indexed,scan⟩ := joined_linkS hc
  have pre := child_completion (child_queue_linkS (indexed_linkS indexed).1).1
  have more := join_from_children pre il loc wl wr hp id cur index total left right
    ca cb queues even rows slab mi
  unfold joinBody joinBill
  refine Amt.bind more (by omega) ?_
  rintro v F cost calls price ⟨pv,len,filled⟩
  obtain ⟨u,n,c,sort,le,fee,pu,stack,mem,d,data⟩ :=
    filled.readyS indexed sa pv il rows loc ca.fit ca.upper cb.upper room wl wr ba bb
  obtain ⟨_,post⟩ := filled.post
  obtain ⟨_,wait⟩ := filled.right
  have run := use_run_counted scan pu d ys wait.indices.1
  have bill := d.slab.len
  unfold rowsBill at run
  unfold tableBill at fee
  refine (Amt.steps (k1 := c) (K := (20+(3+67*a.2.2.length+36*F.length+74*cap+5)))
    sort le le_rfl ?_).mono (by omega) (fun _ _ _ _ _ z => z)
  refine Amt.bind run le_rfl ?_
  rintro t ⟨out,J⟩ used hashes bound ⟨paid,pt,res⟩
  have writes := join_writes d filled.pre.length_le ca.upper cb.upper post.keep.mem mem res.mem
  have size : d3.capacity i = cap := rows.2.2.1
  obtain ⟨desc',batch⟩ := res.batch (st := st) (pairs := pairs) d data size desc ba bb cb.fit writes
  exact Amt.pure ⟨by omega,⟨out,rfl⟩,pt.trans (BitVec.add_assoc ..),res.stack.trans stack,res.here,desc',res.full,
    res.completed data.bounds.high size bill filled.pre rfl,batch,writes⟩

theorem join_childS {A B : PSt} {pairs : List (Nat × Nat)}
    (hc : CodeAt im pc (joinedCodeS leave w)) (sa : OrderAtS im (pc+800+1236))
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
      (joinBill i m cap es.length st a b) fun t z _ _ =>
        t.pc = pc+1944 ∧ t.getReg .x2 = s.getReg .x2 ∧ Here t i ∧ d3.top.Descriptors t ys ∧
        fullCount t i = z.2.1 ∧ Completed t i (.join es A B st pairs) z ∧ Batch t (.join m cap l r) i z.1 ∧
        MemEqOutside (joinWrites i m cap es.length a b) s t := by
  exact (join_child_countedS hc sa il loc wl wr hp id cur index total left right ca cb queues even rows slab
    mi desc room ba bb).mono le_rfl (fun _ _ _ _ _ p => p.2.2)

def upCodeS : List (BitVec 32) :=
  [0x00300313,0x04640863,0x00147313,0x04030063,0x00145413,
   0x00500193,0x00500213,0x0ce00313,0x00647a63,0x00741313,0x01230333,0x01c36183,0x05c36203,
   0x00418ab3,0x00f70e37,0x00341313,
   0x01c30333,0x00033d03,0x821ff06f,0x00140413,0xfe0ff06f,0x00100413,
   0xb31ff06f]

def scheduleS (root : BitVec 32) := downCode ++ joinedCodeS 0x46647e63 root ++ upCodeS ++ orderCodeS

theorem schedule_lengthS (root : BitVec 32) : (scheduleS root).length = 554 := rfl

theorem schedule_linkS (hc : CodeAt im pc (scheduleS w)) :
    CodeAt im pc downCode ∧ CodeAt im (pc+60) (joinedCodeS 0x46647e63 w) ∧
    CodeAt im (pc+2004) upCodeS := by
  obtain ⟨first,_⟩ := Survive.Fold91.split_code hc
  obtain ⟨first,last⟩ := Survive.Fold91.split_code first
  obtain ⟨a,b⟩ := Survive.Fold91.split_code first
  exact ⟨a,b,last⟩

theorem schedule_orderS (hc : CodeAt im pc (scheduleS w)) : CodeAt im (pc+2096) orderCodeS :=
  (Survive.Fold91.split_code hc).2

shrincs_block upRootTestS := symRun {} (upCodeS.take 2) 4096#64 2

shrincs_block upParityS := symRun {} ((upCodeS.drop 2).take 2) 4096#64 2

shrincs_block upSiblingS := symRun {} ((upCodeS.drop 19).take 2) 4096#64 2

shrincs_block upRootS := symRun {} (upCodeS.drop 21) 4096#64 2

theorem up_testS (hc : CodeAt im pc upCodeS) (hp : s.pc = pc)
    (id : s.getReg .x8 = W i) (hi : i < 824) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if i = 3 then pc+84 else pc+8) ∧
      t.getReg .x8 = W i ∧ t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x18 = s.getReg .x18 ∧
      ∀ p, t.getMem p = s.getMem p := by
  have link : CodeAt im pc (upCodeS.take 2) := by simpa using CodeAt.sub hc 0 2 (by decide)
  have g : RegsPreserved [.x6] s
      (upRootTestS.res.st.toState s (upRootTestS.res.pc.eval s + (pc-4096#64))) :=
    SymState.regsPreserved rfl s _
  refine ⟨_,symRun_reloc upRootTestS rfl link s hp trivial,?_,id,rfl,g .x18 (by decide),fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if s.getReg .x8 == 3#64 then 4180#64 else 4104#64) + (pc-4096#64) = _
  have eq : (s.getReg .x8 == 3#64) = true ↔ i = 3 := by
    simp [id,W,← BitVec.toNat_inj]; omega
  simp only [eq]
  split
  · exact bv_reloc_pc0 pc 84
  · exact bv_reloc_pc0 pc 8

theorem up_test_sideS (hc : CodeAt im pc upCodeS) (hp : s.pc = pc)
    (id : s.getReg .x8 = W i) (ne : i ≠ 3) (hi : i < 824) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = (if i%2 = 0 then pc+76 else pc+16) ∧
      t.getReg .x8 = W i ∧ t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x18 = s.getReg .x18 ∧
      ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,run,pv,iv,sv,xv,mv⟩ := up_testS hc hp id hi
  rw [if_neg ne] at pv
  have g : RegsPreserved [.x6] v
      (upParityS.res.st.toState v (upParityS.res.pc.eval v + (pc+8-4096#64))) :=
    SymState.regsPreserved rfl v _
  refine ⟨_,run.trans (symRun_reloc upParityS rfl (CodeAt.sub hc 2 2 (by decide)) v pv trivial),
    ?_,iv,sv,(g .x18 (by decide)).trans xv,mv⟩
  rw [SymState.toState_pc]
  change (if (v.getReg .x8 &&& 1#64) == 0#64 then 4164#64 else 4104#64) + (pc+8-4096#64) = _
  have eq : ((v.getReg .x8 &&& 1#64) == 0#64) = true ↔ i%2 = 0 := by
    rw [iv]
    simp [W,← BitVec.toNat_inj]
  simp only [eq]
  split
  · exact bv_reloc_off pc 8 4164 76 rfl
  · exact bv_reloc_off pc 8 4104 16 rfl

theorem sibling_runS (hc : CodeAt im (pc+2004) upCodeS) (hp : s.pc = pc+2004)
    (id : s.getReg .x8 = W (2*i)) (hi : i < 412) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = pc+4 ∧ t.getReg .x8 = W (2*i+1) ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,run,pv,iv,sv,_,mv⟩ := up_test_sideS hc hp id (by omega) (by omega)
  rw [if_pos (by omega)] at pv
  refine ⟨_,run.trans (symRun_reloc upSiblingS rfl (CodeAt.sub hc 19 2 (by decide)) v pv trivial),
    ?_,?_,sv,mv⟩
  · rw [SymState.toState_pc,BitVec.add_assoc pc 2004 _]
    exact bv_reloc_off pc 2080 2020 4 rfl
  · change v.getReg .x8 + 1#64 = _
    rw [iv]; exact bv_ofNat_add (2*i) 1

/-- The root step keeps the node table base `x18` it is entered with (the root's right child is a
join node, whose visit ends with `x18 = 0x40000`). -/
theorem root_runS (hc : CodeAt im (pc+2004) upCodeS) (hp : s.pc = pc+2004)
    (id : s.getReg .x8 = W 3) (tbl : s.getReg .x18 = 0x40000) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = pc+860 ∧ t.getReg .x8 = 1 ∧ t.getReg .x18 = 0x40000 ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,run,pv,_,sv,xv,mv⟩ := up_testS hc hp id (by decide)
  rw [if_pos rfl] at pv
  have g : RegsPreserved [.x8] v
      (upRootS.res.st.toState v (upRootS.res.pc.eval v + (pc+2004+84-4096#64))) :=
    SymState.regsPreserved rfl v _
  refine ⟨_,run.trans (symRun_reloc upRootS rfl (CodeAt.sub hc 21 2 (by decide)) v pv trivial),
    ?_,rfl,(g .x18 (by decide)).trans (xv.trans tbl),sv,mv⟩
  rw [SymState.toState_pc,BitVec.add_assoc pc 2004 _]
  exact bv_reloc_off pc 2088 2868 860 rfl

shrincs_block upParentS := symRun {} ((upCodeS.drop 4).take 5) 4096#64 5

shrincs_block upPtrsS := symRun {} ((upCodeS.drop 9).take 2) 4096#64 2

shrincs_block upReadS := symRun {} ((upCodeS.drop 11).take 2) 4096#64 2

shrincs_block upSumS := symRun {} ((upCodeS.drop 13).take 4) 4096#64 4

shrincs_block upRestoreS := symRun {} ((upCodeS.drop 17).take 2) 4096#64 2

theorem parent_runS (hc : CodeAt im pc upCodeS) (hp : s.pc = pc)
    (id : s.getReg .x8 = W (2*i+1)) (il : 2 ≤ i) (hi : i < 412) :
    ∃ t, Steps im s 9 9 t ∧ t.pc = (if i < 206 then pc+36 else pc+52) ∧
      t.getReg .x8 = W i ∧ t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x3 = W 5 ∧ t.getReg .x4 = W 5 ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,run,pv,iv,sv,xv,mv⟩ := up_test_sideS hc hp id (by omega) (by omega)
  rw [if_neg (by omega)] at pv
  have shift : v.getReg .x8 >>> 1 = W i := by
    rw [iv]
    apply BitVec.eq_of_toNat_eq
    simp [W,Nat.shiftRight_eq_div_pow]; omega
  have g : RegsPreserved [.x3,.x4,.x6,.x8] v
      (upParentS.res.st.toState v (upParentS.res.pc.eval v + (pc+16-4096#64))) :=
    SymState.regsPreserved rfl v _
  refine ⟨_,run.trans (symRun_reloc upParentS rfl (CodeAt.sub hc 4 5 (by decide)) v pv trivial),
    ?_,shift,(g .x18 (by decide)).trans xv,rfl,rfl,sv,mv⟩
  rw [SymState.toState_pc]
  change (if !(v.getReg .x8 >>> 1).ult 206#64 then 4132#64 else 4116#64) + (pc+16-4096#64) = _
  have lt : (!(v.getReg .x8 >>> 1).ult 206#64) = true ↔ ¬ i < 206 := by
    simp [shift,W,BitVec.ult]; omega
  by_cases h : i < 206
  · rw [if_neg (mt lt.mp (not_not.mpr h)),if_pos h]; exact bv_reloc_off pc 16 4116 36 rfl
  · rw [if_pos (lt.mpr h),if_neg h]; exact bv_reloc_off pc 16 4132 52 rfl

theorem read_bothS (hc : CodeAt im pc upCodeS)
    (hp : s.pc = if i < 206 then pc+36 else pc+52) (id : s.getReg .x8 = W i)
    (tbl : i < 206 → s.getReg .x18 = 0x40000) (h3 : s.getReg .x3 = W 5) (h4 : s.getReg .x4 = W 5)
    (hi : i < 412) :
    ∃ t n, Steps im s n n t ∧ n ≤ 4 ∧ t.pc = pc+52 ∧ t.getReg .x8 = W i ∧
      t.getReg .x3 = W (prefixCount s (2*i)) ∧ t.getReg .x4 = W (prefixCount s (2*i+1)) ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  by_cases small : i < 206
  · rw [if_pos small] at hp
    have first := symRun_reloc upPtrsS rfl (CodeAt.sub hc 9 2 (by decide)) s hp trivial
    let v := upPtrsS.res.st.toState s (upPtrsS.res.pc.eval s + (pc+36-4096#64))
    have pv : v.pc = pc+44 := bv_reloc_off pc 36 4104 44 rfl
    have row : v.getReg .x6 = W (stateAddr (2*i)) := child_ptr id (tbl small)
    have next := symRun_reloc upReadS rfl (CodeAt.sub hc 11 2 (by decide)) v pv (by
      simp only [Result.obligs,upReadS.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
        accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
        BitVec.toNat_ofNat]
      omega)
    simp only [prefixCount,if_pos (by omega : 2*i < 412),if_pos (by omega : 2*i+1 < 412)]
    exact ⟨_,_,first.trans next,by decide,bv_reloc_off pc 44 4104 52 rfl,id,read_prefix row 0,
      read_prefix row 1,rfl,fun _ => rfl⟩
  · rw [if_neg small] at hp
    simp only [prefixCount,if_neg (by omega : ¬2*i < 412),if_neg (by omega : ¬2*i+1 < 412)]
    exact ⟨s,0,Steps.refl _,by decide,hp,id,h3,h4,rfl,fun _ => rfl⟩

theorem ascend_runS (hc : CodeAt im (pc+2004) upCodeS) (hp : s.pc = pc+2004)
    (id : s.getReg .x8 = W (2*i+1)) (il : 2 ≤ i) (hi : i < 412)
    (tbl : i < 206 → s.getReg .x18 = 0x40000)
    (saved : s.getMem (W (checkpoint i)) = W st)
    (lft : prefixCount s (2*i) = nl) (rgt : prefixCount s (2*i+1) = nr) :
    ∃ t n, Steps im s n n t ∧ n ≤ 19 ∧ t.pc = pc+60 ∧ t.getReg .x8 = W i ∧
      t.getReg .x26 = W st ∧ t.getReg .x21 = W (nl+nr) ∧
      t.getReg .x3 = W nl ∧ t.getReg .x4 = W nr ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,a,pv,iv,xv,x3,x4,sv,mv⟩ := parent_runS hc hp id il hi
  obtain ⟨u,n,b,le,pu,iu,left,right,su,mu⟩ := read_bothS hc pv iv (fun h => xv.trans (tbl h)) x3 x4 hi
  have eq (j : Nat) : prefixCount v j = prefixCount s j := by simp only [prefixCount,fullCount,mv]
  rw [eq,lft] at left
  rw [eq,rgt] at right
  have sum := symRun_reloc upSumS rfl (CodeAt.sub hc 13 4 (by decide)) u pu trivial
  let z := upSumS.res.st.toState u (upSumS.res.pc.eval u + (pc+2004+52-4096#64))
  have pz : z.pc = pc+2004+68 := bv_reloc_off (pc+2004) 52 4112 68 rfl
  have addr : z.getReg .x6 = W (checkpoint i) := checkpoint_ptr iu
  have last := symRun_reloc upRestoreS rfl (CodeAt.sub hc 17 2 (by decide)) z pz (by
    simp only [Result.obligs,upRestoreS.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,addr,W,checkpoint,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  refine ⟨_,_,((a.trans b).trans sum).trans last,by change 9+n+4+2 ≤ 19; omega,?_,iu,?_,
    (congrArg₂ (· + ·) left right).trans (bv_ofNat_add ..),left,right,su.trans sv,
    fun p => (mu p).trans (mv p)⟩
  · rw [SymState.toState_pc,BitVec.add_assoc pc 2004 _]
    exact bv_reloc_off pc 2072 2084 60 rfl
  · simp only [SymState.toState_getReg,upRestoreS.res,RegFile.get,E.eval]
    rw [addr]
    exact (mu _).trans ((mv _).trans saved)

theorem tip_leaveS (hc : CodeAt im pc (joinedCodeS 0x46647e63 w))
    (hp : s.pc = pc+792) (id : s.getReg .x8 = W i) (il : 412 ≤ i) (hi : i < 824) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc+1944 ∧ t.getReg .x8 = W i ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,run,pv,gv,mv⟩ := child_routeS (indexed_linkS (joined_linkS hc).1).1 hp id hi
  rw [if_neg (by omega)] at pv
  exact ⟨v,run,pv,(gv _ (by decide)).trans id,gv .x2 (by decide),mv⟩

structure VisitedS (pc : Word) (s t : MachineState) (i : Nat) (l : Tr) (L : PSt)
    (a : Top.Child) : Prop where
  exit : t.pc = pc+2004
  id : t.getReg .x8 = W i
  foot : Foot i L.es.length s t
  ready : ReadyChild t i l L a
  wf : Wf l a.1
  base : i < 412 → t.getReg .x18 = 0x40000

def VisitS (im : Image) (pc : Word) (l : Tr) :=
  ∀ {s : MachineState} {ys : List (List Node)} {L : PSt} {i k x : Nat},
    s.pc = pc+4 → s.getReg .x8 = W i → 2 ≤ i → Located 3 l i k x →
    d3.top.Descriptors s ys → Rows d3.top s ys l i k x → Room l →
    Even l L → Wf l L → Pd l L → Restored d3.top s l i L →
    Amt im s (batchP (htCtx 3 0 ys) l k x L) (traverseBill l L) fun t a _ calls =>
      VisitedS pc s t i l L a ∧ calls + tot L ≤ l.hardAt

theorem tip_visitS (hc : CodeAt im pc (scheduleS w)) (cap : Nat) : VisitS im pc (.tip cap) := by
  intro s ys L i k x hp id il loc hd rows _ ev wf _ data
  cases L with
  | join => exact ev.elim
  | tip es =>
    have five : cap = 5 := loc.tip.1
    subst cap
    have low : 412 ≤ i := rows.1
    have hi : i < 824 := rows.2.1
    have size : es.length ≤ 5 := ev
    obtain ⟨down,code,_⟩ := schedule_linkS hc
    obtain ⟨v,start,pv,iv,_,sv,mv⟩ := schedule_test down hp id hi
    rw [if_neg (by omega)] at pv
    have f : Foot i es.length s v := Foot.same sv mv
    have desc := f.rows.descriptors hd
    have child := (child_queue_linkS (indexed_linkS (joined_linkS code).1).1).1
    have run := tip_child child pv loc iv desc (f.rows.rows rows) ev
      ((intact_same mv).restore il rows data ev wf)
    let c := htCtx 3 0 ys
    have result : PathInv (fun z : Top.Child => z.2.1 = 5 ∧ ∃ F, z.1 = .tip F)
        (batchP c (.tip 5) k x (.tip es)) := by
      rw [batchP]
      refine PathInv.bind (tips_wf c (fun _ _ _ => rfl) k x _ es wf.2) fun E h => ?_
      exact ⟨show E.length = 5 by have := h.1; omega,E,rfl⟩
    have sim := Wk.Amt.inv (Wk.Amt.inv run result) (batch_wf c (fun _ _ _ => rfl) _ k x _ wf)
    apply Amt.mono (K := 3+(34+62*(5-es.length)+3)) _ (tip_price size) (fun _ _ _ _ _ h => h)
    apply Amt.steps start le_rfl le_rfl
    rw [← bind_pure (batchP _ _ _ _ _)]
    refine Amt.bind sim (Nat.le_add_right ..) ?_
    rintro u a cost calls bound ⟨⟨⟨number,pu,sp,idx,du,ca,ba,mem⟩,len,F,eq⟩,good,_⟩
    obtain ⟨t,leave,pt,it,stack,mt⟩ := tip_leaveS code pu idx low hi
    have g : Foot i es.length u t := Foot.same stack mt
    have span := span_of il hi
    have ready : ReadyChild u i (.tip 5) (.tip es) a := by
      refine ⟨by rw [prefixCount,if_neg (by omega),len],ca,?_,ba⟩
      have fit : a.1.es.length ≤ slots i := ca.fit
      rw [eq] at fit ⊢
      exact fit
    have body := Foot.ofTip span rows.2.2.1 size sp mem
    have le : 3 ≤ 34+62*(5-es.length)+3-cost := by omega
    refine (Amt.steps (k1 := 3) (K := 0) leave (by omega) (by omega) (Amt.pure ?_)).mono
      le (fun _ _ _ _ _ r => r)
    exact ⟨⟨pt.trans (BitVec.add_assoc ..),it,(f.trans body).trans g,
      ready.move span (g.rows.descriptors du) (intact_same mt),good,fun h => absurd h (by omega)⟩,number.le⟩

theorem join_returnS (hc : CodeAt im pc (scheduleS w)) (sa : OrderAtS im (pc+60+800+1236)) (il : 2 ≤ i)
    (loc : Located 3 (.join m cap l r) i k x) (hd : d3.top.Descriptors orig ys)
    (rows : Rows d3.top orig ys (.join m cap l r) i k x) (room : Room (.join m cap l r))
    (ev : Even (.join m cap l r) (.join es L R st pairs))
    (wf : Wf (.join m cap l r) (.join es L R st pairs))
    (pd : Pd (.join m cap l r) (.join es L R st pairs))
    (rest : Restored d3.top orig (.join m cap l r) i (.join es L R st pairs))
    (saved : orig.getMem (W (checkpoint i)) = W st)
    (left : Foot (2*i) L.es.length orig s) (ready : ReadyChild s (2*i) l L a)
    (wa : Wf l a.1) (right : VisitedS pc s u (2*i+1) r R b) :
    Amt im u (joinBody (htCtx 3 0 ys) m cap k x a b es st pairs)
      (19+joinBill i m cap es.length st a b) fun t z _ calls =>
        (Wf (.join m cap l r) z.1 → VisitedS pc orig t i (.join m cap l r) (.join es L R st pairs) z) ∧
        calls+es.length ≤ 2*cap := by
  obtain ⟨_,code,upCodeS⟩ := schedule_linkS hc
  have hi : i < 412 := rows.2.1
  have span := span_of il (by omega)
  obtain ⟨keep,save,le,re⟩ := child_frames il hi
    (lazy_size rows.2.2.2.2.2.2.2.1 ev.2.2.2.1) (lazy_size rows.2.2.2.2.2.2.2.2 ev.2.2.2.2) left right.foot
  have cu := ready.afterRight (by omega) hi (right.foot.rows.descriptors (left.rows.descriptors hd)) right.foot
  obtain ⟨v,n,run,cost,pv,iv,idx,total,lft,rgt,sp,mv⟩ :=
    ascend_runS upCodeS right.exit right.id il hi (fun _ => right.base (by omega)) (save.trans saved) cu.full right.ready.full
  have pre : Foot i es.length orig v :=
    ((left.up (e := 0) (by omega) (by decide)).trans
      (right.foot.up (by omega) (by decide))).trans (Foot.same sp mv)
  have desc := pre.rows.descriptors hd
  have input := parent_input il rows ev wf rest desc (keep.trans fun _ _ _ => mv _)
    (eqr_chain le (fun _ _ _ => mv _)) (eqr_chain re (fun _ _ _ => mv _))
  have ca := cu.move (span_of (by omega) (by omega)) desc (intact_same mv)
  have cb := right.ready.move (span_of (by omega) (by omega)) desc (intact_same mv)
  apply Amt.steps run cost cost
  refine (join_child_countedS code sa il loc wa right.wf pv iv input.cursor idx total lft rgt ca.done cb.done
    input.children ⟨ev.2.1,ev.2.2.1⟩ (pre.rows.rows rows) input.slab pd.1 desc room ca.batch cb.batch).mono le_rfl ?_
  rintro t z _ _ _ ⟨paid,⟨out,eq⟩,pt,stack,here,_,full,done,batch,mem⟩
  have foot := Foot.join span hi ev.1 rows.2.2.1 rows.2.2.2.1 ca.done.fit cb.done.fit stack mem
  refine ⟨fun good => ⟨pt.trans (BitVec.add_assoc ..),here.id,pre.trans foot,
    ⟨?_,done,?_,batch⟩,good,fun _ => here.base⟩,paid⟩
  · rw [prefixCount,if_pos hi]; exact full
  · have size : z.1.es.length ≤ slots i := done.fit
    rw [eq] at size ⊢
    exact ⟨size,ca.sized,cb.sized⟩

theorem join_visitS (hc : CodeAt im pc (scheduleS w)) (sa : OrderAtS im (pc+60+800+1236)) (vl : VisitS im pc l) (vr : VisitS im pc r) :
    VisitS im pc (.join m cap l r) := by
  intro s ys S i k x hp id il loc hd rows room ev wf pd rest
  cases S with
  | tip => exact ev.elim
  | join es L R st pairs =>
    have hi : i < 412 := rows.2.1
    have span := span_of il (by omega)
    have even : L.es.length = (st+1)/2 ∧ R.es.length = st/2 := ⟨ev.2.1,ev.2.2.1⟩
    obtain ⟨down,_,upCodeS⟩ := schedule_linkS hc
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
          (Wf (.join m cap l r) z.1 → VisitedS pc s t i (.join m cap l r) (.join es L R st pairs) z) ∧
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
    obtain ⟨u,go,pu,iu,su,mu⟩ := sibling_runS upCodeS left.exit left.id hi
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
    have total := join_price il hi rows.2.2.2.1 rl.cap rr.cap ca.done right.ready.done ev
    refine (join_returnS hc sa il loc desc rs room ev wf pd data saved fl ra left.wf right).mono
      (by unfold bill; omega) ?_
    rintro z c _ _ _ ⟨endAt,count⟩
    refine ⟨fun good => ?_,by simp only [tot,Tr.hardAt]; omega⟩
    have finish := endAt good
    exact { finish with foot := f.trans finish.foot }

theorem visitS (hc : CodeAt im pc (scheduleS w)) (sa : OrderAtS im (pc+60+800+1236)) (l : Tr) : VisitS im pc l := by
  induction l with
  | tip cap => exact tip_visitS hc cap
  | join _ _ _ _ vl vr => exact join_visitS hc sa vl vr

theorem schedule_runsS (hc : CodeAt im pc (scheduleS w)) (sa : OrderAtS im (pc+60+800+1236)) (jump : MatchJumpS (pc+860) (base+504) w) :
    Runs im base pc sp := by
  intro s ys m n l r L R shape hp stack hd el er wl wr pl pr dl dr
  have loc : Located 3 (.join m n l r) 1 9 0 := shape ▸ located_top
  have rows : Rows d3.top s ys (.join m n l r) 1 9 0 := shape ▸ hd.1
  obtain ⟨_,_,_,_,_,_,_,rl,rr⟩ := rows
  obtain ⟨lc,rc,_⟩ := rooms shape
  obtain ⟨lcost,rcost⟩ := root_price shape el er rl.cap rr.cap
  obtain ⟨down,code,upCodeS⟩ := schedule_linkS hc
  refine ⟨0xf52000,fun t a => VisitedS pc s t 2 l L a,?_,?_⟩
  · obtain ⟨v,start,pv,iv,sv,mv⟩ := schedule_start down hp
    have f : Foot 2 L.es.length s v := Foot.same sv mv
    apply Amt.mono _ lcost (fun _ _ _ _ _ h => h)
    apply Amt.steps start le_rfl le_rfl
    refine (visitS hc sa l pv iv (by decide) loc.join.2.2.1 (f.rows.descriptors hd) (f.rows.rows rl)
      lc el wl pl ((intact_same mv).restore (by decide) rl dl el wl)).mono le_rfl ?_
    rintro t a _ _ _ ⟨left,paid⟩
    exact ⟨{left with foot := f.trans left.foot},paid⟩
  intro t a left _ _ _
  obtain ⟨u,go,pu,iu,su,mu⟩ := sibling_runS (i := 1) upCodeS left.exit left.id (by decide)
  have f := left.foot.trans (Foot.same su mu)
  have du := f.rows.descriptors hd
  have ra := left.ready.move (span_of (by decide) (by decide)) du (intact_same mu)
  have safe := f.other (k := 3) (fun _ p q => Sub.neZ (i := 1) (by decide) p q)
  have init := safe.restore (by decide) rr dr er wr
  have h := visitS hc sa r pu iu (by decide) loc.join.2.2.2 du (f.rows.rows rr) rc er wr pr init
  apply Amt.mono _ rcost (fun _ _ _ _ _ p => p)
  apply Amt.steps go le_rfl le_rfl
  rw [← bind_pure (batchP _ _ _ _ _)]
  refine Amt.bind h (Nat.le_add_right ..) ?_
  rintro y b kb nb kb' ⟨right,paid⟩
  obtain ⟨v,ret,pv,iv,tbl,sv,mv⟩ := root_runS upCodeS right.exit right.id (right.base (by decide))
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
  have queue := (child_queue_linkS (indexed_linkS (joined_linkS code).1).1).2
  rw [BitVec.add_assoc] at queue
  obtain ⟨z,k,run,price,res,input⟩ := root_from_childrenS queue (by rw [← BitVec.add_assoc]; exact sa) pv jump shape iv tbl dv data ca.done cb.done
  refine (Amt.steps (k1 := 5) (K := arrangeBill 1 m+3) ret (by omega) (by omega) ?_).mono
    (by omega) (fun _ _ _ _ _ p => p)
  exact Amt.steps (K := 0) run price price (Amt.pure ⟨res,input,paid⟩)

/-- The signer's schedule (Yukon, signer A): `scheduleS` at 0x39cc, selector base 0x3488. -/
theorem signer_jumpS : MatchJumpS (0x39cc+860) (0x3488+504) 0x906400e3 := rfl

theorem signer_sortS : sortSiteS ((0x39cc : Word)+60+800+1236) = 0x3488+216 := by decide

theorem signer_runsS (hc : CodeAt im 0x39cc (scheduleS 0x906400e3)) (sort : CodeAt im (0x3488+216) CODE_sort) :
    Runs im 0x3488 0x39cc sp :=
  schedule_runsS hc ⟨schedule_orderS hc, by rw [signer_sortS]; exact sort⟩ signer_jumpS

end SignerScheduleS

end Sr.TopE.Select.Fallback

end ShrincsGolfCandidate.S2769.Machine

/-! # Composition of the signer with the sparse search and retry controller -/
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Signer
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.MemPreds
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open OracleComp Riscv Scheme Survive.Starts
open Survive.Release (At Ready)
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open ShrincsGolfCandidate.S2795.Wire (wirePrfMsg)
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

/-- The suffix of signWithFuelS after the sparse top tree, including the
failure path where the message PRF must not be queried. -/
def signRest (sk : SecretKey) (msg : Message) (z : TreeOut × Sparse.Cache) :
    OracleComp HashSpec (Option Sig) := do
  match z.1.top with
  | none => pure none
  | some pair =>
    let a ← hQuery (wirePrfMsg (skPrfOf sk) msg)
    Bud.signLoopS searchP (Bud.againU fullUP) (skSeedOf sk) msg ⟨pair, z.2⟩ (saltSeed a) M_FTS 0 0 {}

/-- Includes the terminating ECALL on either exit. -/
def cycleBound : Nat := 62813232980

def signResult (spent : Nat) (e : Execution) (o : Option Sig) (blocks _calls : Nat) : Prop :=
  (if e.exit = .success then some (readBuffer e.state 80 2754) else none) = o ∧
  e.compressions = blocks ∧ spent + e.cycles ≤ cycleBound

/-- A negative result is an explicit HALT with status one, including on a
top-tree miss. Keep the final fetch and status across execution charges. -/
def signHalt (im : Image) (spent : Nat) (e : Execution) (o : Option Sig) (blocks calls : Nat) : Prop :=
  signResult spent e o blocks calls ∧ Loop.Done im e.state o ∧
  e.exit = (if o.isSome then .success else .failure)

/-- Expose the indexed simulation before projecting away the cycle slack.
Every branch of this relation matches the next ideal query exactly. -/
def Simulation (imgs : Program → Image) : Prop :=
  ∀ sk msg, ExecSim (signHalt (imgs .sign) 0)
    (execute (imgs .sign) CYCLE_LIMIT (initialState (Top.sub69 layout69 imgs) .sign (sk,msg)))
    (Bud.signIdealS searchP (Bud.againU fullUP) sk msg)

/-- Only successful top searches reach the message PRF and retry loop. -/
def AfterRelease (p : Parts) (pc : BitVec 64) : Prop :=
  ∀ (sk : SecretKey) (msg : Message) (t : RiscvZkvm.Rv64.MachineState)
      (z : TreeOut × Sparse.Cache) (stepsUsed : Nat),
    stepsUsed ≤ Survive.Release.budget →
    Out (Sparse.treeM searchP (skSeedOf sk)) z →
    ∀ q, z.1.top = some q → t.pc = pc + 72 → Ready p t sk msg ⟨q, z.2⟩ →
    ExecSim (signHalt p.image (SFit.layer 3 + 13615824)) (execute p.image (CYCLE_LIMIT - stepsUsed) t)
      (signRest sk msg z)

def body (tail : List (BitVec 32)) :=
  Release.code ++ (Begin.code ++ (Strip.code ++ (Loop.code ++ tail)))

/-- The caller supplies both the shared child search and the digest continuation.
The latter starts immediately after the trial HASH at base + 660. -/
theorem linked {p : Parts} (h : p.Fits) (children tail : List (BitVec 32))
    (rest : p.rest = children ++ body tail) (d : BitVec 21)
    (dec : decodeInstruction p.stop = some (.base (.JAL .x0 d)))
    (target : 0x3484 + signExtend21 d = Release.entry children) :
    let base := Release.entry children
    At p.image base ∧ CodeAt p.image 0x39cc children ∧
    CodeAt p.image (base+72) Begin.code ∧ CodeAt p.image (base+340) Strip.code ∧
    CodeAt p.image (base+544) Loop.code ∧ CodeAt p.image (base+660) tail ∧
    p.image.byteSize = 13924 + 4*(children.length+tail.length) + p.extra.length := by
  obtain ⟨rel,child,init,b,size⟩ :=
    Begin.linked h children (Strip.code ++ (Loop.code ++ tail)) rest d dec target
  obtain ⟨strip,loop⟩ := Fold91.split_code b
  change CodeAt p.image (Release.entry children+340+204) (Loop.code ++ tail) at loop
  rw [BitVec.add_assoc] at loop
  obtain ⟨ctl,last⟩ := Fold91.split_code loop
  refine ⟨rel,child,init,strip,ctl,?_,?_⟩
  · change CodeAt p.image (Release.entry children+544+116) tail at last
    rw [BitVec.add_assoc] at last
    exact last
  · rw [size,List.length_append,List.length_append,show Strip.code.length = 51 from rfl,
      show Loop.code.length = 29 from rfl]
    omega

def steps := 67+(1281+Loop.budget M_FTS 0)
def cycles := 202+1305+Loop.budget M_FTS 0

/-- The old once-only price includes the former one-instruction entry.
Substitute the full loader and confirm the margin at the offer caps. -/
def packedOnce := SG_ONCE + (DpBoot.setupCycles - 1)

theorem packed_headroom :
    packedOnce = 283601965 ∧
    packedOnce + (REJ_CAP + 1) * SG_TRY + M_FTS * SFit.trial + 5905277909 = CYCLE_LIMIT ∧
    packedOnce + (REJ_CAP + 1) * (SG_TRY + 47 * SG_OFFERS) + M_FTS * SFit.trial < CYCLE_LIMIT ∧
    CYCLE_LIMIT ≤ packedOnce + (REJ_CAP + 1) * (SG_TRY + 48 * SG_OFFERS) + M_FTS * SFit.trial := by
  repeat' constructor <;> decide

theorem cycle_account :
    SFit.layer 3 + 13615824 + (cycles+1) = cycleBound ∧
    cycleBound + 5906243756 = CYCLE_LIMIT := by
  constructor <;> decide

theorem room : Release.budget + (steps+1) ≤ CYCLE_LIMIT ∧
    SFit.layer 3 + 13615824 + (cycles+1) < CYCLE_LIMIT := by
  constructor <;> decide +kernel

theorem Simulation.cycles_le {imgs : Program → Image} (run : Simulation imgs)
    (hash : Hash) (input : Input Red.Sizes69 .sign) :
    (evalWithAnswerFn hash ((Top.sub69 layout69 imgs).run .sign input)).cycles ≤ cycleBound := by
  obtain ⟨sk,msg⟩ := input
  refine le_of_eq_of_le (eval_run_cycles (Top.sub69 layout69 imgs) .sign (sk,msg) hash) ?_
  have cost := ((run sk msg).eval hash).1.2.2
  rwa [Nat.zero_add] at cost

theorem Simulation.ok {imgs : Program → Image} (run : Simulation imgs) :
    Top.ProgOkP layout69 imgs .sign := by
  rintro hash ⟨sk,msg⟩
  let sub := Top.sub69 layout69 imgs
  have sim := run sk msg
  obtain ⟨out,blocks,_⟩ := (sim.eval hash).1
  exact ⟨(eval_run_output sub .sign (sk,msg) hash).trans out,
    (eval_run_compressions sub .sign (sk,msg) hash).trans blocks,
    (hashCalls_run sub .sign (sk,msg) hash).trans (sim.hashCalls_eq hash),
    lt_of_le_of_lt (run.cycles_le hash (sk,msg)) (by decide)⟩

section
variable {p : Parts} {base : Word} (h : p.Fits)
    (init : CodeAt p.image (base+72) Begin.code)
    (hc : CodeAt p.image (base+544) Loop.code)
    (setup : CodeAt p.image (base+340) Strip.code)
    (miss : Loop.Miss p (base+544)) (attempt : Loop.Attempt p (base+544))
include h init hc setup miss attempt

theorem finish_run (sk : SecretKey) (msg : Message) (s : MachineState)
    (z : TreeOut × Sparse.Cache) (q) (ok : z.1.top = some q) (range : Loop.CacheRange z.2)
    (pos : s.pc = base+72) (ready : Ready p s sk msg ⟨q,z.2⟩) :
    SimRun p.image s (signRest sk msg z) steps (Loop.Post p.image cycles) := by
  rw [signRest,ok]
  refine ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.SimRun.bind_flat
    (m₂ := 1281+Loop.budget M_FTS 0) (Begin.salt0_run h init pos ready) ?_
  rintro t x c ⟨last,first,rfl⟩ _
  obtain ⟨u,st,head⟩ := Strip.run h setup (last.trans (BitVec.add_assoc base 72 268)) first
  rw [BitVec.add_assoc] at head
  have tail := Loop.loop_run hc miss attempt (top := ⟨q,z.2⟩) range (Nat.zero_add _) (by decide) head
  refine (SimRun.steps_then st tail).conseq le_rfl ?_
  rintro _ _ _ ⟨c',⟨done,cap⟩,_,rfl⟩ _
  exact ⟨done,by simp only [ExecCost.add,cycles]; omega⟩

theorem after_release : AfterRelease p base := by
  intro sk msg t z n hn out q ok pos ready
  have fuel := room.1
  refine (finish_run h init hc setup miss attempt sk msg t z q ok (Loop.Range.cache_range out) pos ready).halt (by omega) ?_
  rintro u o c ⟨⟨halt,service,status,out⟩,cap⟩ _
  refine ⟨halt,service,⟨?_,rfl,(Nat.add_le_add_left (Nat.add_le_add_right cap 1) _).trans_eq
    cycle_account.1⟩,⟨halt,service,status,out⟩,?_⟩
  · cases o <;> simp [status]
    exact out _ rfl
  · cases o <;> simp [status]

theorem simulate (embeddedAt : CodeAt p.image 0x5144 DpBoot.embedded) {imgs : Program → Image} (image : imgs .sign = p.image)
    (release : At p.image base) (runs : Sr.TopE.Select.Runs p.image 0x3488 0x39cc 0xfa0000) :
    Simulation imgs := by
  intro sk msg
  let sub := Top.sub69 layout69 imgs
  have pick : Sr.TopE.Select.ChildrenS p.image 0x3488 0xfa0000#64 := Sr.TopE.Select.signer_childrenS (p.link h).children runs
  have tree := Release.start_run h embeddedAt release (sub := sub) rfl image pick sk msg
  have sim : ExecSim (signHalt p.image 0)
      (execute p.image CYCLE_LIMIT (initialState sub .sign (sk,msg)))
      (Bud.signIdealS searchP (Bud.againU fullUP) sk msg) := by
    have fuel := room.1
    refine tree CYCLE_LIMIT (by omega) (signRest sk msg) (signHalt p.image 0) ?_
    rintro t z c ⟨⟨post,_,bound⟩,out⟩ used
    unfold Release.ResultAt at post
    cases top : z.1.top with
    | none =>
      rw [top] at post
      obtain ⟨halt,service,fail⟩ := post
      have left : 1 ≤ CYCLE_LIMIT - c.steps := by omega
      rw [← Nat.sub_add_cancel left,execute_halt _ halt service,signRest,top]
      refine ExecSim.pure ⟨⟨?_,rfl,?_⟩,⟨halt,service,fail,by simp⟩,?_⟩
      · simp [Execution.charge,fail]
      · rw [Nat.zero_add]
        exact (Nat.add_le_add_right bound 1).trans (by decide)
      · simp [Execution.charge,fail]
    | some q =>
      rw [top] at post
      have finish := after_release h init hc setup miss attempt
      refine (finish sk msg t z c.steps used out q top post.1 post.2).conseq ?_
      rintro e o b n ⟨⟨output,blocks,cost⟩,done⟩
      exact ⟨⟨output,congrArg (c.blocks + ·) blocks,
        by rw [Nat.zero_add]; exact (Nat.add_le_add_right bound _).trans cost⟩,done⟩
  rw [← image] at sim
  exact sim

theorem sign_ok (embeddedAt : CodeAt p.image 0x5144 DpBoot.embedded) {imgs : Program → Image} (image : imgs .sign = p.image)
    (release : At p.image base) (runs : Sr.TopE.Select.Runs p.image 0x3488 0x39cc 0xfa0000) :
    Top.ProgOkP layout69 imgs .sign := by
  exact (simulate h init hc setup miss attempt embeddedAt image release runs).ok

end

/-- The signer entry, including both failure lists and all four digest
rejection branches. The middle of the field decoder is available for
the continuation of a cache miss or a cached subtree. -/
theorem linked_attempt {p : Parts} (h : p.Fits) (children mid rest : List (BitVec 32))
    (len : mid.length = 2092) (bodyEq : p.rest = children ++ body (Loop.tail mid rest))
    (d : BitVec 21) (dec : decodeInstruction p.stop = some (.base (.JAL .x0 d)))
    (target : 0x3484 + signExtend21 d = Release.entry children) :
    let base := Release.entry children
    At p.image base ∧ CodeAt p.image 0x39cc children ∧
    CodeAt p.image (base+72) Begin.code ∧ CodeAt p.image (base+340) Strip.code ∧
    CodeAt p.image (base+544) Loop.code ∧ Loop.At p.image (base+544) ∧
    CodeAt p.image (base+1404) mid ∧ CodeAt p.image (base+9884) rest ∧
    p.image.byteSize = 23148 + 4*(children.length+rest.length) + p.extra.length := by
  obtain ⟨entry,child,init,strip,loop,tail,size⟩ :=
    linked h children (Loop.tail mid rest) bodyEq d dec target
  have pos : Release.entry children + 544 + 116 = Release.entry children + 660 :=
    BitVec.add_assoc _ 544 116
  rw [← pos] at tail
  obtain ⟨atLoop,m,r⟩ := Loop.linked len tail
  rw [BitVec.add_assoc] at m r
  refine ⟨entry,child,init,strip,loop,atLoop,m,r,?_⟩
  rw [size]
  simp only [Loop.tail,List.length_append,len,show Loop.Gate.code.length = 74 from rfl,
    show Loop.Fields.start.length = 84 from rfl,show Loop.Short.code.length = 28 from rfl,
    show Loop.Fields.finish.length = 28 from rfl]
  omega

section
variable {p : Parts} (h : p.Fits) (children mid rest : List (BitVec 32))
    (len : mid.length = 2092) (bodyEq : p.rest = children ++ body (Loop.tail mid rest))
    (d : BitVec 21) (dec : decodeInstruction p.stop = some (.base (.JAL .x0 d)))
    (target : 0x3484 + signExtend21 d = Release.entry children)
    {imgs : Program → Image} (image : imgs .sign = p.image)
    (runs : Sr.TopE.Select.Runs p.image 0x3488 0x39cc 0xfa0000)
    (fresh : Loop.Fresh p (Release.entry children+544))
include h len bodyEq dec target image runs fresh

theorem simulate_of_fresh (embeddedAt : CodeAt p.image 0x5144 DpBoot.embedded) : Simulation imgs := by
  obtain ⟨entry,_,init,strip,loop,atLoop,_⟩ := linked_attempt h children mid rest len bodyEq d dec target
  exact simulate h init loop strip (Loop.Gate.miss h atLoop.gate)
    (Loop.attempt_of_fresh h atLoop fresh) embeddedAt image entry runs

theorem sign_of_fresh (embeddedAt : CodeAt p.image 0x5144 DpBoot.embedded) : Top.ProgOkP layout69 imgs .sign :=
  (simulate_of_fresh h children mid rest len bodyEq d dec target image runs fresh embeddedAt).ok

end

section
variable {p : Parts} (h : p.Fits) (children trees rest : List (BitVec 32))
    (len : trees.length = 2012)
    (bodyEq : p.rest = children ++ body (Loop.tail (Loop.Resume.code ++ trees) rest))
    (d : BitVec 21) (dec : decodeInstruction p.stop = some (.base (.JAL .x0 d)))
    (target : 0x3484 + signExtend21 d = Release.entry children)
    {imgs : Program → Image} (image : imgs .sign = p.image)
    (runs : Sr.TopE.Select.Runs p.image 0x3488 0x39cc 0xfa0000)
    (work : CodeAt p.image (Release.entry children+1724) trees →
      CodeAt p.image (Release.entry children+9884) rest →
      Loop.Resume.Trees p (Release.entry children+544) ∧ CodeAt p.image 0x5144 DpBoot.embedded)
include h len bodyEq dec target image runs work

/-- Install the retry exits in the first 80 words of the decoder gap. -/
theorem simulate_of_trees : Simulation imgs := by
  have size : (Loop.Resume.code ++ trees).length = 2092 := by
    rw [List.length_append,len,show Loop.Resume.code.length = 80 from rfl]
  obtain ⟨_,_,_,_,_,_,mid,tail,_⟩ := linked_attempt h children _ rest size bodyEq d dec target
  have embeddedAt : CodeAt p.image 0x5144 DpBoot.embedded := by
    have addr : Release.entry children+544+860 = Release.entry children+1404 := BitVec.add_assoc _ 544 860
    rw [← addr] at mid
    obtain ⟨_,start⟩ := Loop.Resume.linked mid
    rw [BitVec.add_assoc] at start
    exact (work start tail).2
  exact simulate_of_fresh h children _ rest size bodyEq d dec target image runs
    (Loop.Resume.fresh_at h (fun x y => (work x y).1) mid tail) embeddedAt

theorem sign_of_trees : Top.ProgOkP layout69 imgs .sign :=
  (simulate_of_trees h children trees rest len bodyEq d dec target image runs work).ok

end

/-- Yukon, signer A: the runtime prefix at 0x39cc is the keygen's schedule (`scheduleS`, 554 words, with its
root branch and sorter call re-encoded for the signer), then the packer at 0x4274 and three never-executed
words: 632 words, as the old schedule copy, so everything from 0x43ac on keeps its address. -/
def signerPrefix : List (BitVec 32) :=
  Sr.TopE.Select.Fallback.scheduleS 0x906400e3 ++ (packCode ++ [19,19,19])

theorem signerPrefix_length : signerPrefix.length = 632 := by
  rw [signerPrefix,List.length_append,Sr.TopE.Select.Fallback.schedule_lengthS,List.length_append,
    packCode,RvsPackP.packCodeImpl_len]
  rfl

/-- The postorder traversal is the first block after startup. Its return
jumps back to the T3 matcher, before the retry space is leased. It calls the selector's sorter at 0x3560. -/
theorem scheduled {p : Parts} (h : p.Fits) {suffix : List (BitVec 32)}
    (bodyEq : p.rest = signerPrefix ++ suffix) :
    Sr.TopE.Select.Runs p.image 0x3488 0x39cc 0xfa0000 := by
  have rest := (p.link h).rest
  rw [bodyEq] at rest
  apply Sr.TopE.Select.Fallback.signer_runsS
  · exact (Fold91.split_code (Fold91.split_code rest).1).1
  · exact (Sr.TopE.Select.install (p.link h).picker (stop := 0x3484) ⟨BitVec.ofNat 21 (2^21-212),rfl,rfl⟩).1.sort

section
variable {p : Parts} (h : p.Fits) (trees rest : List (BitVec 32))
    (len : trees.length = 2012)
    (bodyEq : p.rest = signerPrefix ++ body (Loop.tail (Loop.Resume.code ++ trees) rest))
    (stop : p.stop = 0x7290006f) {imgs : Program → Image} (image : imgs .sign = p.image)
    (work : CodeAt p.image (0x43ac+1724) trees → CodeAt p.image (0x43ac+9884) rest →
      Loop.Resume.Trees p (0x43ac+544) ∧ CodeAt p.image 0x5144 DpBoot.embedded)
include h len bodyEq stop image work

theorem simulate_scheduled : Simulation imgs := by
  have entry : Release.entry signerPrefix = 0x43ac := by
    rw [Release.entry,Fold91.next,signerPrefix_length]
    rfl
  exact simulate_of_trees h signerPrefix trees rest len bodyEq 0xf28 (by rw [stop]; rfl)
    (by rw [entry]; rfl) image (scheduled h bodyEq) (by rw [entry]; exact work)

theorem sign_scheduled : Top.ProgOkP layout69 imgs .sign :=
  (simulate_scheduled h trees rest len bodyEq stop image work).ok

end

/-- The suffix after the last carry starts at 0x54bc. The 53 reserved
words in the old offer gap keep the packed search at its linked address. -/
def parts (gap tail : List (BitVec 32)) (fOpen : List (BitVec 32) := []) : Parts :=
  ⟨[19],(fOpen ++ List.replicate 52 19).take 52,0x1080306f,0x5290206f,0x7290006f,Loop.Row.exit,
    signerPrefix ++ body (Loop.tail (Loop.Resume.code ++ (Loop.Row.body ++ gap)) tail),[]⟩

theorem parts_layout (gap tail : List (BitVec 32)) (fOpen : List (BitVec 32) := []) :
    Loop.Row.Layout (parts gap tail fOpen) :=
  ⟨rfl,rfl,rfl,rfl⟩

variable {gap tail fOpen : List (BitVec 32)}

theorem parts_length (len : gap.length = 1351) :
    (parts gap tail fOpen).rest.length = 3103 + tail.length := by
  simp only [parts,signerPrefix_length,body,Loop.tail,
    List.length_append,Loop.Row.body_length,len,
    show Release.code.length = 18 from rfl,show Begin.code.length = 67 from rfl,
    show Strip.code.length = 51 from rfl,show Loop.code.length = 29 from rfl,
    show Loop.Gate.code.length = 74 from rfl,show Loop.Fields.start.length = 84 from rfl,
    show Loop.Short.code.length = 28 from rfl,show Loop.Resume.code.length = 80 from rfl,
    show Loop.Fields.finish.length = 28 from rfl]
  omega

theorem parts_fit (len : gap.length = 1351) (limit : tail.length = 89) :
    (parts gap tail fOpen).Fits := by
  refine ⟨by simp only [parts,List.length_cons,List.length_nil,List.length_take,
    List.length_append,List.length_replicate]; omega,Nat.zero_le _,rfl,?_,
    by rw [parts_length len,limit],rfl⟩
  rw [parts_length len]
  change 140252+4*(3103+tail.length)+0 < 2^20
  omega

theorem parts_size (len : gap.length = 1351) (limit : tail.length = 89) :
    (parts gap tail fOpen).image.byteSize = 25676 + 4*tail.length := by
  rw [Parts.byteSize _ (parts_fit len limit),parts_length len]
  change 13264+4*(3103+tail.length)+0 = _
  omega

/-- Yukon, signer A: the packer sits in the runtime prefix, at 0x4274 (after the 554-word schedule). -/
theorem parts_pack_at (fit : (parts gap tail fOpen).Fits) :
    CodeAt (parts gap tail fOpen).image 0x4274 packCode := by
  have rest := ((parts gap tail fOpen).link fit).rest
  change CodeAt _ 0x39cc (signerPrefix ++ _) at rest
  have pk := (Fold91.split_code (Fold91.split_code rest).1).2
  rw [Fold91.next,Sr.TopE.Select.Fallback.schedule_lengthS,
    show (0x39cc : Word) + BitVec.ofNat 64 (4*554) = 0x4274 from by decide] at pk
  exact (Fold91.split_code pk).1

/-- The 52-word batch hole of the lower image starts at 0x1c48; its prefix is `fOpen`. -/
theorem parts_batch_at (fit : (parts gap tail fOpen).Fits) (hf : fOpen.length ≤ 52) :
    CodeAt (parts gap tail fOpen).image 0x1c48 fOpen := by
  have hb : (parts gap tail fOpen).body.length < 2 ^ 32 := by
    have cap := ((parts gap tail fOpen).runtime_valid fit).1
    rw [(parts gap tail fOpen).image_eq,Link.convert_byteSize] at cap
    unfold MAX_PROGRAM_BYTES at cap
    omega
  have hm := Link.fallback_length (parts gap tail fOpen).scan (parts gap tail fOpen).batch fit.space
  have hc : CodeAt (parts gap tail fOpen).runtime
      (Link.fallbackRoot Sr.UO.offerPre (parts gap tail fOpen).scan + 268#64)
      (parts gap tail fOpen).batch := by
    rw [(parts gap tail fOpen).image_eq]
    refine (Link.fallback_code Sr.UO.offerPre _ _
      (parts gap tail fOpen).scan (parts gap tail fOpen).batch fit.space ?_).2.2.2.2.1
    rw [← Link.wots_length Sr.UO.offerPre _ _ hm]
    exact hb
  change CodeAt _ 0x1c48 _ at hc
  have hl : ((parts gap tail fOpen).batch).length ≤ 52 := by
    change ((fOpen ++ List.replicate 52 19).take 52).length ≤ 52
    exact List.length_take_le _ _
  have hc' := (parts gap tail fOpen).lift_at hc (by
    change DpBoot.clear 7240 _ = true
    simp only [DpBoot.clear,DpBoot.holes,List.all_cons,List.all_nil,Bool.and_true,
      Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    omega)
  have sub := CodeAt.sub hc' 0 fOpen.length (by
    change 0 + fOpen.length ≤ ((fOpen ++ List.replicate 52 19).take 52).length
    simp only [List.length_take,List.length_append,List.length_replicate]; omega)
  have e : (((fOpen ++ List.replicate 52 19).take 52).drop 0).take fOpen.length = fOpen := by
    rw [List.drop_zero,List.take_take,Nat.min_eq_left hf,List.take_left' rfl]
  change CodeAt _ 0x1c48 ((((fOpen ++ List.replicate 52 19).take 52).drop 0).take fOpen.length) at sub
  rw [e] at sub
  exact sub

section
variable (len : gap.length = 1351) (limit : tail.length = 89)
    {imgs : Program → Image} (image : imgs .sign = (parts gap tail fOpen).image)
    (work : let p := parts gap tail fOpen
      (∀ k, Loop.Row.At p k) → CodeAt p.image 0x544c (Loop.Carry.code 0) →
      CodeAt p.image 0x5114 Loop.Row.scanRankCode →
      CodeAt p.image 0x54bc gap → CodeAt p.image 0x6a48 tail → Loop.Resume.Trees p 0x45cc)
include len limit image work

theorem simulate_parts : Simulation imgs := by
  have fit : (parts gap tail fOpen).Fits := parts_fit len limit
  refine simulate_scheduled fit (Loop.Row.body ++ gap) tail ?_ rfl rfl image ?_
  · rw [List.length_append,Loop.Row.body_length,len]
  intro rows post
  obtain ⟨hc,last⟩ := Fold91.split_code rows
  rw [Fold91.next,Loop.Row.body_length] at last
  obtain ⟨placed,carry⟩ := Loop.Row.linked (parts_layout gap tail fOpen) hc
  obtain ⟨scan,embedded⟩ := Loop.Row.scan_and_embedded_at hc
  exact ⟨work placed carry scan last post, embedded⟩

theorem parts_ok : Top.ProgOkP layout69 imgs .sign :=
  (simulate_parts len limit image work).ok

end

section
variable (len : gap.length = 1351) (limit : tail.length = 89)
    {imgs : Program → Image} (image : imgs .sign = (parts gap tail fOpen).image)
    (work : let p := parts gap tail fOpen
      CodeAt p.image 0x5114 Loop.Row.scanRankCode →
      CodeAt p.image 0x54bc gap → CodeAt p.image 0x6a48 tail → Loop.Row.Suffix p)
include len limit image work

theorem simulate_of_suffix : Simulation imgs := by
  refine simulate_parts len limit image ?_
  intro p hc carry scan front back
  have fit : (parts gap tail fOpen).Fits := parts_fit len limit
  exact @Loop.Row.trees (parts gap tail fOpen) fit (parts_layout gap tail fOpen) hc carry
    (Loop.Row.finish_of_suffix fit (work scan front back))

theorem sign_of_suffix : Top.ProgOkP layout69 imgs .sign :=
  (simulate_of_suffix len limit image work).ok

end

end ShrincsGolfCandidate.S2769.Machine.Survive.Signer

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (skSeedOf)
open ShrincsGolfCandidate.S2795.Machine.RodInit (seed_lo seed_hi)
open Ntt.Pass (w)
open Starts (Parts)
open OracleComp OracleSpec StrideRun
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

/-- After the F rounds the lower-layer records, pointers and retry data
are still available in the machine that starts the eighth search. -/
structure Retained (p : Parts) (gd : GoodDigest) (sk : SecretKey) (msg : Message) (top : Scheme.Top)
    (x : BitVec 256) (fuel i j : Nat) (c : PrefixCache)
    (w2 w1 w0 : Selected) (a2 a1 a0 : Active) (t : MachineState) : Prop where
  saved : Resume.Saved p t sk msg top x fuel i j gd.pos
  pending : Resume.Pending t j c
  digest : DigMem t gd
  two : Held 2 gd w2 a2 t (t.getMem (Carry.slot 2))
  one : Held 1 gd w1 a1 t (t.getMem (Carry.slot 1))
  zero : Held 0 gd w0 a0 t (t.getMem (Carry.slot 0))
  carry : t.getMem 0x1a038 = w (auth0Strip 0 (sibling gd.pos 0 w0.pair)).2

variable {p : Parts} {sk : SecretKey} {msg : Message} {top : Scheme.Top} {x : BitVec 256}
  {fuel i j : Nat} {gd : GoodDigest} {c : PrefixCache} {w2 w1 w0 : Selected} {a2 a1 a0 : Active}
  {s t : MachineState} {o : FtsSignP.OwnerOut}

/-- The F search may reuse the T3 workspace between the cache and the
retry heaps. The active traces and the three winner pointers stay live. -/
def Stable (s t : MachineState) := ∀ q : Word,
  q.toNat < 80 ∨ (0x10000 ≤ q.toNat ∧ q.toNat < 0x40000) ∨
    (0x100000 ≤ q.toNat ∧ q.toNat < 0x700000) ∨
    (0xb80000 ≤ q.toNat ∧ q.toNat < 0xeda000) ∨ 0xfa0000 ≤ q.toNat →
      t.getMem q = s.getMem q

theorem Retained.keep (fit : p.Fits)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s)
    (keep : Stable s t) (dig : DigMem t gd) :
    Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t := by
  have held {r : Fin 3} {win : Selected} {active : Active}
      (h : Held r gd win active s (s.getMem (Carry.slot r.castSucc))) :
      Held r gd win active t (t.getMem (Carry.slot r.castSucc)) := by
    rw [keep _ (by fin_cases r <;> decide)]
    apply h.keep
    · have := FreshRows.slab_room r
      intro q lo hi
      apply keep; omega
    · intro k hk q hq
      obtain ⟨ll,lr,lim,_⟩ := Store.bounds r hk
      apply keep; omega
  refine ⟨input.saved.keep fit (fun q hq => keep q (by omega)),
    ⟨input.pending.prefixAt.keep ?_,input.pending.one,input.pending.zero⟩,
    dig,held input.two,held input.one,held input.zero,
    (keep _ (by decide)).trans input.carry⟩
  · intro a ha
    apply keep
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega

theorem retain (fit : p.Fits) (input : Input p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s)
    (ready : FtsSignP.Ready s t gd o) :
    Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t := by
  refine Retained.keep fit ⟨input.saved,input.pending,input.digest,input.two,input.one,input.zero,input.carry⟩
    ?_ (FtsSignP.dig_frame ready.frame ?_ input.digest)
  · intro q hq
    apply ready.frame
    simp [FtsSignP.rdR,slotA]
    omega
  · intro n lo mid hi
    simp [FtsSignP.rdR,slotA]
    omega

/-- Restrict a loaded byte array to a word-aligned prefix or suffix. -/
theorem loaded_prefix {a : Nat} {xs ys : List Byte} (h : DataAt (xs ++ ys) a t)
    (len : xs.length % 8 = 0) : DataAt xs a t := by
  intro i hi
  have v := h i (by rw [List.length_append]; omega)
  rw [Machine.drop_take_left (by omega)] at v
  exact v

theorem loaded_suffix {a n b : Nat} {xs ys : List Byte} (h : DataAt xs a t)
    (atBase : a+n = b) (aligned : n%8 = 0) (part : xs.drop n = ys) : DataAt ys b t := by
  subst ys b
  intro i hi
  rw [List.length_drop] at hi
  have v := h (n/8+i) (by omega)
  rw [show 8*(n/8+i) = n+8*i by omega,← Nat.add_assoc,← List.drop_drop] at v
  exact v

/-- All three F tables follow the four lower search books in the linked image. -/
theorem f_loaded (fit : p.Fits) (data : DataAt p.runtime.data (dataBase p.runtime) t)
    {u : Nat} (hu : u = 4 ∨ u = 5 ∨ u = 6) : DataAt (fTable u) (fAddr u) t := by
  let extra := p.extra ++ Sr.UO.Retry.Lower.books
  obtain ⟨le,al⟩ := p.data_fit fit
  obtain ⟨_,_,_,pos,eq⟩ := Link.linked (Link.conversions p.body) extra le al
  have all : DataAt fTables RO_SEARCH_F t := by
    refine loaded_prefix (ys := signDataSections.flatMap Prod.snd) ?_ (by rw [fTables_length])
    exact loaded_suffix (n := 74624 + extra.length) data ((Nat.add_assoc _ _ _).symm.trans pos)
      (by change extra.length%16 = 0 at al; omega) eq
  have len (k : Nat) : (fTable k).length%8 = 0 := by rw [fTable_length]; omega
  have l4 := fTable_length 4
  have l5 := fTable_length 5
  unfold fTables at all
  have mid : DataAt (fTable 5 ++ fTable 6) (fAddr 5) t :=
    loaded_suffix all (n := (fTable 4).length) (by rw [l4]; rfl) (len _) List.drop_left
  rcases hu with rfl | rfl | rfl
  · exact loaded_prefix all (len _)
  · exact loaded_prefix mid (len _)
  · exact loaded_suffix mid (n := (fTable 5).length) (by rw [l5]; rfl) (len _) List.drop_left

theorem search_inputs (fit : p.Fits)
    (old : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t)
    (out : FtsSignP.Ready s t gd o) :
    DataAt (fTable gd.pos.uLog) (fAddr gd.pos.uLog) t ∧
    Sr.UO.Guard.Describes gd.pos.uLog 0 (ftsShape gd.pos.uLog) ∧
    (∀ d < 3, (gd.ch.digits 0).getD d 0 ≤ CodeW.cap 0 d ∧
      t.getMem (0x1240 + w (8*d)) = w ((gd.ch.digits 0).getD d 0)) ∧
    (∀ i < fTips gd.pos.uLog, NodeAt t (w (0xc0000+64*i)) (o.1.getD i 0).1 ∧
      NodeAt t (w (0xc0020+64*i)) (o.1.getD i 0).2) := by
  have u := FtsSignP.uLog_mem gd.pos
  refine ⟨f_loaded fit old.saved.inp.1 u,Sr.UO.Guard.describes_fts (by omega),?_,?_⟩
  · intro d hd
    have caps := owner_caps gd 0 (gd.owner 0) (by decide)
    have len : d < (ownerDigits gd 0 (gd.owner 0)).length := by
      rw [caps.1]
      exact lt_of_lt_of_le hd (show 3 ≤ 4 by decide)
    exact ⟨caps.2.2 d len,out.digits d len⟩
  · intro i hi
    have h := out.tops i (by rw [out.length]; exact hi)
    rw [show 0xc0000+64*i+32 = 0xc0020+64*i by omega] at h
    exact h

def after (sk : SecretKey) (top : Scheme.Top) (x : BitVec 256) (i : Nat)
    (gd : GoodDigest) (c : PrefixCache) (w2 w1 w0 : Selected) (a2 a1 a0 : Active)
    (o : FtsSignP.OwnerOut) : OracleComp HashSpec Outcome := do
  let cr := (auth0Strip 0 (sibling gd.pos 0 w0.pair)).2
  let k := gd.pos.uLog + 3
  let ctx := ftsCtx gd.pos.nat o.1 (gd.ch.digits 0)
  let r ← fullUP (upCtx ctx k 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0))
    (accU (skipOK 0) 0 cr) (ftsShape gd.pos.uLog) k
  let some (f,d0) ← askFts gd (r.map fun v =>
      (openFts gd v.1 o.2.1 o.2.2, (decodeHWotsTarget 0 cr v.2).getD []))
    | return .inl (c.mark gd.pos 0)
  let o3 ← signTopM (skSeedOf sk) top gd.pos w2.word
  let os := [openLayer gd.pos 0 w0 a0 d0,openLayer gd.pos 1 w1 a1 w0.word,
    openLayer gd.pos 2 w2 a2 w1.word,o3]
  return .inr (encodeSig (mkSig (saltAt (saltSeed x) i) gd.pos f fun k => os.getD k o3))

theorem last_eq : last sk top x i gd c w2 w1 w0 a2 a1 a0 =
    ftsRoundsM (skSeedOf sk) gd ROUNDS [] >>= after sk top x i gd c w2 w1 w0 a2 a1 a0 := by
  rw [last,fts_again]
  simp only [ftsOfferU,bind_assoc]
  refine bind_congr fun ⟨tops,g,eds⟩ => ?_
  simp only [after,pure_bind]
  rfl

def AfterRounds (p : Parts) : Prop :=
  ∀ {sk msg top x fuel i j gd c w2 w1 w0 a2 a1 a0 s t o},
    CacheRange top.cache → i+fuel = M_FTS → j ≤ REJ_CAP →
    Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t →
    FtsSignP.Ready s t gd o →
    SimRun p.image t (after sk top x i gd c w2 w1 w0 a2 a1 a0 o) 457838617
      (post p gd sk msg top x fuel i j 346399206)

/-- The F caller hands the empty queues to the lazy walk. The guard, edge
and digit statements now refer to the machine after the table expansion. -/
structure SearchReady (gd : GoodDigest) (o : FtsSignP.OwnerOut) (t : MachineState) : Prop where
  pc : t.pc = 0x6244
  stack : t.getReg .x2 = 0xfa0000
  desc : Sr.UO.Guard.Grid.Descriptors gd.pos.uLog t
  tree : Sr.Packed.TreeAt (Sr.UO.Guard.Grid.plan gd.pos.uLog) t (ftsShape gd.pos.uLog) 1
    (PSt.init (ftsShape gd.pos.uLog))
  digits : ∀ d < 3, (gd.ch.digits 0).getD d 0 ≤ CodeW.cap 0 d ∧
    t.getMem (0x1240 + w (8*d)) = w ((gd.ch.digits 0).getD d 0)
  tops : TopsAt t 0xc0000 o.1
  length : o.1.length = fTips gd.pos.uLog
  guard : NodeAt t (w (slotA 0)) o.2.1
  size : o.2.2.length = 43
  edges : ∀ i < 43, NodeAt t (w (slotA (4+i))) (o.2.2.getD i 0)
  rows : ∀ d < gd.pos.uLog+4, ∀ z < 2^d, Sr.UO.Guard.Grid.Row t gd.pos.uLog d z
  clear : ∀ k < 49152, t.getMem (w (0x9e0000+8*k)) = 0

def AfterGrid (p : Parts) : Prop :=
  ∀ {sk msg top x fuel i j gd c w2 w1 w0 a2 a1 a0 t o},
    CacheRange top.cache → i+fuel = M_FTS → j ≤ REJ_CAP →
    Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t → SearchReady gd o t →
    SimRun p.image t (after sk top x i gd c w2 w1 w0 a2 a1 a0 o) 457677646
      (post p gd sk msg top x fuel i j 346238235)

open Sr.UO.Guard.Grid in
theorem grid_run (fit : p.Fits) (hc : CodeAt p.image 0x6174 Sr.UO.Guard.Grid.code)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t)
    (out : FtsSignP.Ready s t gd o) :
    ∃ v, Steps p.image t (Sr.UO.Guard.Grid.charge gd.pos.uLog) (Sr.UO.Guard.Grid.charge gd.pos.uLog) v ∧
      Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 v ∧ SearchReady gd o v := by
  have u := FtsSignP.uLog_mem gd.pos
  have hu : 4 ≤ gd.pos.uLog := by omega
  have hv : gd.pos.uLog ≤ 6 := by omega
  obtain ⟨data,_,dg,_⟩ := search_inputs fit input out
  obtain ⟨v,run,pc,b⟩ := Sr.UO.Guard.Grid.run hc out.pos hu hv input.digest.uLog data
  have node {n : Nat} {y : ShrincsGolfCandidate.S2795.Node}
      (bound : n+16 < 0x40040 ∨ 0x50000 ≤ n ∧ n+16 < 0x9e0000) :
      NodeAt t (w n) y → NodeAt v (w n) y :=
    FtsSignP.node_frame b.frame (by omega) (by simp [Sr.UO.Guard.Grid.writes]; omega)
  refine ⟨v,run,input.keep fit ?_ (FtsSignP.dig_frame b.frame ?_ input.digest),
    pc,b.sp.trans out.stack,b.descriptors hu hv,b.tree hu hv,?_,?_,out.length,
    node (by decide) out.guard,out.size,fun k hk => node (by unfold slotA; omega) (out.edges k hk),b.rows,b.clear⟩
  · intro q hq
    apply b.frame
    simp [Sr.UO.Guard.Grid.writes]; omega
  · intro n lo mid hi
    simp [Sr.UO.Guard.Grid.writes]; omega
  · intro d hd
    refine ⟨(dg d hd).1,(b.frame _ ?_).trans (dg d hd).2⟩
    interval_cases d <;> simp [Sr.UO.Guard.Grid.writes,w]
  · intro k hk
    have le := (Sr.UO.Guard.guard_room hu (by omega)).2.2.2.2.2.2.1
    change 0xc0000 + 64*(8*gd.pos.U) ≤ 0xc8000 at le
    have := out.length
    exact ⟨node (by omega) (out.tops k hk).1,node (by omega) (out.tops k hk).2⟩

theorem guard_blocks (fit : p.Fits) :
    Sr.UO.Guard.Blocks p.image ∧
      CodeAt p.image 0x2414 Sr.UO.Guard.pickCode := by
  have bound : 1815+p.tail.length < 2^32 := by
    have := fit.limit
    unfold MAX_PROGRAM_BYTES at this
    rw [p.length]; omega
  obtain ⟨_,_,blocks,pick,_⟩ := Sr.UO.Retry.Lower.linked p.scan p.batch Starts.bootJump
    p.fail p.win p.tail p.extra fit.space bound
    (Sr.UO.Retry.Lower.route_sort _ _ _) (Sr.UO.Retry.Lower.route_head _ _)
  exact ⟨p.lift_guard blocks,p.lift_at pick (by decide)⟩

/-- State at the parent dispatch. The guard subroutine temporarily owns
the word at sp+120. Both search exits must restore the retry stack. -/
structure WalkReady (gd : GoodDigest) (o : FtsSignP.OwnerOut) (t : MachineState) : Prop where
  pc : t.pc = 0x64b8
  here : Sr.Packed.Here t 1
  desc : Sr.UO.Guard.Grid.Descriptors gd.pos.uLog t
  tree : Sr.Packed.TreeAt (Sr.UO.Guard.Grid.plan gd.pos.uLog) t (ftsShape gd.pos.uLog) 1
    (PSt.init (ftsShape gd.pos.uLog))
  args : ∀ d < 3, Sr.UO.Guard.Grid.Walk.Input t gd.pos.nat d (gd.ch.digits 0)
  tops : TopsAt t 0xc0000 o.1
  length : o.1.length = fTips gd.pos.uLog
  guard : NodeAt t (w (slotA 0)) o.2.1
  size : o.2.2.length = 43
  edges : ∀ i < 43, NodeAt t (w (slotA (4+i))) (o.2.2.getD i 0)
theorem WalkReady.env (ready : WalkReady gd o t) :
    Sr.UO.Guard.Grid.Walk.Env t gd.pos.uLog gd.pos.nat o.1 (gd.ch.digits 0) := by
  have lg := FtsSignP.uLog_mem gd.pos
  exact ⟨by omega,by omega,ready.desc,ready.args,ready.tops,ready.length⟩

def AfterEnter (p : Parts) : Prop :=
  ∀ {sk msg top x fuel i j gd c w2 w1 w0 a2 a1 a0 t o},
    CacheRange top.cache → i+fuel = M_FTS → j ≤ REJ_CAP →
    Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t → WalkReady gd o t →
    SimRun p.image t (after sk top x i gd c w2 w1 w0 a2 a1 a0 o) 457677636
      (post p gd sk msg top x fuel i j 346238225)

open Sr.UO.Guard.Grid in
theorem walk_entry_frame (fit : p.Fits) (hc : Sr.UO.Guard.Grid.Walk.At p.image)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t)
    (out : SearchReady gd o t) :
    ∃ v, Steps p.image t 10 10 v ∧ MemEqOutside [(0xf90078,0xf90080)] t v ∧
      Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 v ∧ WalkReady gd o v := by
  obtain ⟨v,run,pc,fixed,here,frame⟩ := Walk.enter_run hc out.pc
  have u := FtsSignP.uLog_mem gd.pos
  have hu : 4 ≤ gd.pos.uLog := by omega
  have hv : gd.pos.uLog ≤ 6 := by omega
  have keep (q : Word) (hq : q.toNat < 0xf90078) : v.getMem q = t.getMem q :=
    frame q (by simp; omega)
  have built : Built v v gd.pos.uLog := by
    refine ⟨?_,?_,rfl,fun _ _ => rfl⟩
    · intro d hd z hz
      have lim := (Nat.pow_le_pow_right (by decide : 0 < 2) hd).trans (width hu hv).1
      rw [pow_succ] at lim
      refine (out.rows d hd z hz).keep ?_ (by omega)
      intro q _ hi
      apply keep
      unfold Sr.Packed.stateAddr at hi
      omega
    · intro k hk
      exact (keep _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (out.clear k hk)
  have node {n : Nat} {y : ShrincsGolfCandidate.S2795.Node} (bound : n+16 < 0xf90078) :
      NodeAt t (w n) y → NodeAt v (w n) y :=
    FtsSignP.node_frame frame (by omega) (by simp; omega)
  have dg := FtsSignP.dig_frame frame (by intro n h1 h2 h3; simp; omega) input.digest
  refine ⟨v,run,frame,input.keep fit ?_ dg,pc,here,built.descriptors hu hv,built.tree hu hv,?_,?_,
    out.length,node (by decide) out.guard,out.size,
    fun k hk => node (by unfold slotA; omega) (out.edges k hk)⟩
  · intro q hq
    apply frame
    simp; omega
  · intro d hd
    refine ⟨fixed,dg.pos,(keep _ ?_).trans (out.digits d hd).2,(out.digits d hd).1,?_⟩
    · interval_cases d <;> decide
    · have h0 : gd.pos.lf0.val < 512 := gd.pos.lf0.isLt
      have h1 : gd.pos.lf1.val < 992 := gd.pos.lf1.isLt
      have h2 : gd.pos.lf2.val < 512 := gd.pos.lf2.isLt
      have h3 : gd.pos.lf3.val < 412 := gd.pos.lf3.isLt
      unfold HTPos.nat
      omega
  · intro k hk
    have lim : o.1.length ≤ 512 := by
      rw [out.length,fTips]
      rcases u with h|h|h <;> rw [h] <;> decide
    exact ⟨node (by omega) (out.tops k hk).1,node (by omega) (out.tops k hk).2⟩

open Sr.UO.Guard.Grid in
theorem walk_entry (fit : p.Fits) (hc : Sr.UO.Guard.Grid.Walk.At p.image)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t)
    (out : SearchReady gd o t) :
    ∃ v, Steps p.image t 10 10 v ∧
      Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 v ∧ WalkReady gd o v := by
  obtain ⟨v,run,_,st,ready⟩ := walk_entry_frame fit hc input out
  exact ⟨v,run,st,ready⟩

theorem after_of_enter (fit : p.Fits) (hc : Sr.UO.Guard.Grid.Walk.At p.image)
    (cont : AfterEnter p) : AfterGrid p := by
  intro sk msg top x fuel i j gd c w2 w1 w0 a2 a1 a0 t o range total cap input out
  obtain ⟨v,run,st,ready⟩ := walk_entry fit hc input out
  refine (SimRun.steps_then run (cont range total cap st ready)).conseq le_rfl ?_
  rintro w y k ⟨b,⟨bill,result⟩,_,rfl⟩ _
  exact ⟨by simp only [ExecCost.add]; omega,result⟩

theorem after_of_grid (fit : p.Fits) (hc : CodeAt p.image 0x6174 Sr.UO.Guard.Grid.code)
    (cont : AfterGrid p) : AfterRounds p := by
  intro sk msg top x fuel i j gd c w2 w1 w0 a2 a1 a0 s t o range total cap input out
  obtain ⟨v,run,st,ready⟩ := grid_run fit hc input out
  have u := FtsSignP.uLog_mem gd.pos
  have price := Sr.UO.Guard.Grid.charge_le (u := gd.pos.uLog) (by omega) (by omega)
  refine (SimRun.steps_then run (cont range total cap st ready)).conseq (by omega) ?_
  rintro w y k ⟨b,⟨bill,result⟩,_,rfl⟩ _
  exact ⟨by simp only [ExecCost.add]; omega,result⟩

theorem suffix_of_rounds (fit : p.Fits) (hc : FtsSignP.At p.image)
    (hO : FtsSignP.OwnerRun p.image) (hP : FtsSignP.RowRun p.image)
    (cont : AfterRounds p) : Suffix p := by
  intro sk msg top x fuel i j gd c w2 w1 w0 a2 a1 a0 s range total cap input
  have inp := input.saved.inp
  have sd : SkSeedInMem s (skSeedOf sk) :=
    ⟨(inp.2.1 2 (by decide)).trans (seed_lo sk),(inp.2.1 3 (by decide)).trans (seed_hi sk)⟩
  have call := FtsSignP.rounds_run hc hO hP input.pc (p.data_at fit inp.1).2.1 input.digest sd
  rw [last_eq]
  refine FtsSignP.passBind call (m₂ := 457838617) ?_ (by decide)
  rintro t o k ⟨out,_,cy⟩
  refine (cont range total cap (retain fit input out) out).conseq le_rfl ?_
  rintro u y b ⟨hy,h⟩ _
  exact ⟨(Nat.add_le_add cy hy).trans (by decide),h⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Signer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 8000

theorem sign_of_rounds {suffix tail : List (BitVec 32)} (len : suffix.length = 1265)
    (limit : tail.length = 89) {imgs : Program → Image}
    (image : imgs .sign = (parts (FtsSignP.controller ++ suffix) tail).image)
    (work : let p := parts (FtsSignP.controller ++ suffix) tail
      CodeAt p.image 0x5614 suffix → CodeAt p.image 0x6a48 tail →
      FtsSignP.OwnerRun p.image ∧ FtsSignP.RowRun p.image ∧ Loop.Row.AfterRounds p) :
    Top.ProgOkP layout69 imgs .sign := by
  have size : (FtsSignP.controller ++ suffix).length = 1351 := by
    rw [List.length_append,FtsSignP.controller_length,len]
  refine sign_of_suffix size limit image ?_
  intro p _ front back
  obtain ⟨hc,rem⟩ := Fold91.split_code front
  obtain ⟨ho,hp,cont⟩ := work rem back
  exact Loop.Row.suffix_of_rounds (parts_fit size limit) hc ho hp cont

/-- Keep the three entry points fixed even when a routine shrinks. -/
def pad (n : Nat) (xs : List (BitVec 32)) := xs ++ List.replicate (n - xs.length) 19

theorem pad_length {n : Nat} {xs : List (BitVec 32)} (h : xs.length ≤ n) :
    (pad n xs).length = n := by
  rw [pad,List.length_append,List.length_replicate]
  omega

def fGap (row owner search : List (BitVec 32)) :=
  FtsSignP.controller ++ (pad 424 row ++ (pad 304 owner ++ pad 537 search))

variable {row owner search tail : List (BitVec 32)}

theorem fGap_length (hr : row.length ≤ 424) (ho : owner.length ≤ 304)
    (hs : search.length ≤ 537) : (fGap row owner search).length = 1351 := by
  simp only [fGap,List.length_append,FtsSignP.controller_length,
    pad_length hr,pad_length ho,pad_length hs]

theorem fGap_linked {im : Image} (hr : row.length ≤ 424) (ho : owner.length ≤ 304)
    (hc : CodeAt im 0x54bc (fGap row owner search)) :
    FtsSignP.At im ∧ CodeAt im 0x5614 row ∧ CodeAt im 0x5cb4 owner ∧ CodeAt im 0x6174 search := by
  obtain ⟨ctrl,rest⟩ := Fold91.split_code hc
  obtain ⟨prep,rest⟩ := Fold91.split_code rest
  obtain ⟨own,final⟩ := Fold91.split_code rest
  rw [Fold91.next,pad_length hr] at own
  rw [Fold91.next,pad_length ho,Fold91.next,pad_length hr] at final
  exact ⟨ctrl,(Fold91.split_code prep).1,(Fold91.split_code own).1,(Fold91.split_code final).1⟩

/-- This conclusion is the two-placement obligation used by the certificate. -/
theorem fGap_runs (hr : row.length ≤ 424) (ho : owner.length ≤ 304)
    (hs : search.length ≤ 537) (limit : tail.length = 89)
    (prep : ∀ {im : Image}, CodeAt im 0x5614 row → FtsSignP.RowRun im)
    (own : ∀ {im : Image}, CodeAt im 0x5cb4 owner → FtsSignP.OwnerRun im)
    (cont : let p := parts (fGap row owner search) tail
      CodeAt p.image 0x6174 search → CodeAt p.image 0x6a48 tail → Loop.Row.AfterRounds p) :
    let p := parts (fGap row owner search) tail
    CodeAt p.image 0x54bc (fGap row owner search) → CodeAt p.image 0x6a48 tail →
      Loop.Row.Suffix p := by
  intro p front back
  obtain ⟨hc,r,o,st⟩ := fGap_linked hr ho front
  exact Loop.Row.suffix_of_rounds (parts_fit (fGap_length hr ho hs) limit) hc (own o) (prep r)
    (cont st back)

/-- Prepend the 52-word descriptor and clearing routine to the search.
The padding before the decoder keeps its return address fixed. -/
def gridGap (row owner walk : List (BitVec 32)) :=
  fGap row owner (Sr.UO.Guard.Grid.code ++ walk)

variable {walk : List (BitVec 32)}

theorem grid_length (hw : walk.length ≤ 485) :
    (Sr.UO.Guard.Grid.code ++ walk).length ≤ 537 := by
  rw [List.length_append,Sr.UO.Guard.Grid.length]
  omega

theorem grid_runs (hr : row.length ≤ 424) (ho : owner.length ≤ 304)
    (hw : walk.length ≤ 485) (limit : tail.length = 89)
    (prep : ∀ {im : Image}, CodeAt im 0x5614 row → FtsSignP.RowRun im)
    (own : ∀ {im : Image}, CodeAt im 0x5cb4 owner → FtsSignP.OwnerRun im)
    (cont : let p := parts (gridGap row owner walk) tail
      CodeAt p.image 0x6244 walk → CodeAt p.image 0x6a48 tail → Loop.Row.AfterGrid p) :
    let p := parts (gridGap row owner walk) tail
    CodeAt p.image 0x54bc (gridGap row owner walk) → CodeAt p.image 0x6a48 tail →
      Loop.Row.Suffix p := by
  refine fGap_runs hr ho (grid_length hw) limit prep own ?_
  intro p hc back
  obtain ⟨start,rest⟩ := Fold91.split_code hc
  exact Loop.Row.after_of_grid (parts_fit (fGap_length hr ho (grid_length hw)) limit)
    start (cont rest back)


theorem walk_length (hw : walk.length ≤ 328) :
    (Sr.UO.Guard.Grid.Walk.code ++ walk).length ≤ 485 := by
  rw [List.length_append,Sr.UO.Guard.Grid.Walk.length]
  omega

theorem walk_runs (hr : row.length ≤ 424) (ho : owner.length ≤ 304)
    (hw : walk.length ≤ 328) (limit : tail.length = 89)
    (prep : ∀ {im : Image}, CodeAt im 0x5614 row → FtsSignP.RowRun im)
    (own : ∀ {im : Image}, CodeAt im 0x5cb4 owner → FtsSignP.OwnerRun im)
    (cont : let p := parts (gridGap row owner (Sr.UO.Guard.Grid.Walk.code ++ walk)) tail
      Sr.UO.Guard.Grid.Walk.At p.image → Sr.UO.Guard.Blocks p.image →
      CodeAt p.image 0x2414 Sr.UO.Guard.pickCode →
      CodeAt p.image 0x64b8 walk → CodeAt p.image 0x6a48 tail → Loop.Row.AfterEnter p) :
    let gap := gridGap row owner (Sr.UO.Guard.Grid.Walk.code ++ walk)
    let p := parts gap tail
    CodeAt p.image 0x54bc gap → CodeAt p.image 0x6a48 tail → Loop.Row.Suffix p := by
  refine grid_runs hr ho (walk_length hw) limit prep own ?_
  intro p hc back
  have fit : p.Fits := parts_fit (fGap_length hr ho (grid_length (walk_length hw))) limit
  obtain ⟨start,rest⟩ := Fold91.split_code hc
  have front := Sr.UO.Guard.Grid.Walk.linked start
  obtain ⟨blocks,pick⟩ := Loop.Row.guard_blocks fit
  exact @Loop.Row.after_of_enter p fit front (cont front blocks pick rest back)

end ShrincsGolfCandidate.S2769.Machine.Survive.Signer

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Carry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795 (nodeLo0 nodeLo1 Node)
open Ntt.Pass (w)
open HtS (lfN)
open Fold91 (split_code)
set_option maxRecDepth 8000

def putRem : List (BitVec 32) := [0x00a43023,0x00b43423]

shrincs_block putRemBlock := symRun {} putRem 0x1000#64 2

def remSlot (l : Nat) := ADDR_CARRY + w (16*(l+1))

theorem putRem_run {im : Image} {pc : Word} {s : MachineState} {l : Nat}
    (hc : CodeAt im pc putRem) (hp : s.pc = pc) (hl : l < 4)
    (ptr : s.getReg .x8 = remSlot l) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc+8 ∧
      t.getMem (remSlot l) = s.getReg .x10 ∧ t.getMem (remSlot l+8#64) = s.getReg .x11 ∧
      (∀ a, a ≠ remSlot l → a ≠ remSlot l+8#64 → t.getMem a = s.getMem a) ∧
      ∀ r, t.getReg r = s.getReg r := by
  have ok : accessValid (s.getReg .x8) 8 = true ∧ accessValid (s.getReg .x8+8) 8 = true := by
    rw [ptr]
    interval_cases l <;> decide
  refine ⟨_,symRun_reloc putRemBlock rfl hc s hp (by
    simp only [Result.obligs,putRemBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BitVec.add_zero]
    exact ok.symm),bv_reloc_pc0 pc 8,?_,?_,?_,?_⟩
  · have ne : remSlot l ≠ remSlot l+8#64 := by interval_cases l <;> decide
    simp [SymState.toState_getMem,putRemBlock.res,memEval,Addr.eval,E.eval,ptr,ne]
  · simp [SymState.toState_getMem,putRemBlock.res,memEval,Addr.eval,E.eval,ptr]
  · intro a ha hb
    simp [SymState.toState_getMem,putRemBlock.res,memEval,Addr.eval,E.eval,ptr,ha,hb]
  · intro r
    cases r <;> rfl

theorem rem_run {im : Image} {pc : Word} {s : MachineState} {l : Nat} {o : LayerOut}
    (hc : CodeAt im 0x61d4 carryCode) (hs : CodeAt im pc putRem) (hl : l < 4)
    (hp : s.pc = 0x61d4) (ra : s.getReg .x1 &&& ~~~1#64 = pc)
    (ptr : s.getReg .x8 = remSlot l) (node : NodeRegs s .x10 .x11 .x12 (o.path.getD 0 0))
    (d : s.getReg .x13 = w (htCarryT l)) :
    ∃ t k c, k ≤ 514 ∧ c ≤ 514 ∧ Steps im s k c t ∧ t.pc = pc+8 ∧
      W2At t (ADDR_CARRY + w (16*(l+1))) (auth0Strip l (o.path.getD 0 0)).1 ∧
      t.getReg .x12 = w (auth0Strip l (o.path.getD 0 0)).2 ∧ RegsPreserved callerClob s t ∧
      ∀ a, a ≠ remSlot l → a ≠ remSlot l+8#64 → t.getMem a = s.getMem a := by
  obtain ⟨v,k,c,bk,bc,call,ret,lo,hi,bit⟩ :=
    carry_run hc s _ l hl hp node.1 node.2.1 node.2.2 d
  obtain ⟨t,save,pt,x,y,mem,regs⟩ := putRem_run hs (ret.1.trans ra) hl
    ((ret.2.1 .x8 (by decide)).trans ptr)
  exact ⟨t,k+2,c+2,by omega,by omega,call.trans save,pt,⟨x.trans lo,y.trans hi⟩,
    (regs _).trans bit,fun r h => (regs _).trans (ret.2.1 r h),
    fun a ha hb => (mem a ha hb).trans (ret.2.2 a (by simp))⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Carry
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (skSeedOf)
open ShrincsGolfCandidate.S2795.Machine.RodInit (seed_lo seed_hi)
open Ntt.Pass (w)
open Starts (Parts)
open OracleComp OracleSpec StrideRun
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
variable {p : Parts} {sk : SecretKey} {msg : Message} {top : Scheme.Top} {x : BitVec 256}
  {fuel i j : Nat} {gd : GoodDigest} {c : PrefixCache} {w2 w1 w0 : Selected} {a2 a1 a0 : Active}
  {s t : MachineState} {o : FtsSignP.OwnerOut}

open Sr.UO.Guard.Grid in
theorem WalkReady.first {im : Image} {m n : Nat} {l r : Tr}
    (ready : WalkReady gd o t) (hc : Route.At im) (hw : Walk.At im) (blocks : Sr.UO.Guard.Blocks im)
    (eq : ftsShape gd.pos.uLog = .join m n l r) :
    let u := gd.pos.uLog
    let ctx := Route.context u gd.pos.nat o.1 (gd.ch.digits 0) (htTree 0 gd.pos.nat) (gd.pos.leafAt 0)
    let h := Route.initial l r
    SimRun im t (fillP m (nextP ctx l (u+2) 0) (nextP ctx r (u+2) 1) (l.cap+r.cap) h)
      (Route.fillCost u l r h) fun v y k =>
        k.cycles + SFit.sortBelow false (ftsShape u) + 1999728 ≤ Sr.Wk.listBudget u ∧
        k.blocks ≤ (ftsShape u).lazyHard ftsWeight (u+3) ∧
        ∃ fee ≤ Route.fillCost u l r h, Route.RootResult u m n l r t h v y fee k.blocks := by
  intro u ctx h
  refine (Route.first_run (tree := htTree 0 gd.pos.nat) (lf := gd.pos.leafAt 0)
    hc hw blocks ready.env ready.pc ready.here ready.tree eq).conseq le_rfl ?_
  rintro v y k ⟨fee,le,_,bill,post⟩ _
  have cap := post.blocks
  rw [← eq] at cap
  have room := Route.room_first ready.env.lo ready.env.hi eq
  unfold ORACLE_QUERY_RISCV_CYCLES at bill
  exact ⟨by dsimp only [u]; omega,by dsimp only [u]; omega,fee,le,post⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Signer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 8000

open Sr.UO.Guard.Grid

/-- Fix the row and owner passes, carry entry, and F walk in the two variable regions.
The tail after the division routine is still available for the opening code. -/
theorem prepared_runs {body extra : List (BitVec 32)}
    (hb : body.length ≤ 184)
    (limit : carryCode.length + extra.length = 89)
    (cont : let gap := gridGap FtsSignP.prepareCode FtsSignP.ownerCode (Walk.code ++ (Route.code ++ body))
      let p := parts gap (carryCode ++ extra)
      Walk.At p.image → Sr.UO.Guard.Blocks p.image → CodeAt p.image 0x2414 Sr.UO.Guard.pickCode →
      Route.At p.image → CodeAt p.image 0x66f8 body → CodeAt p.image 0x6a48 carryCode →
      CodeAt p.image 0x6aac extra → Loop.Row.AfterEnter p) :
    let gap := gridGap FtsSignP.prepareCode FtsSignP.ownerCode (Walk.code ++ (Route.code ++ body))
    let p := parts gap (carryCode ++ extra)
    CodeAt p.image 0x54bc gap → CodeAt p.image 0x6a48 (carryCode ++ extra) → Loop.Row.Suffix p := by
  have hw : (Route.code ++ body).length ≤ 328 := by rw [List.length_append,Route.length]; omega
  refine walk_runs FtsSignP.prepare_fits FtsSignP.owner_fits hw (by rwa [List.length_append])
    FtsSignP.prepare_run FtsSignP.owner_run ?_
  intro p walk blocks pick front back
  obtain ⟨entry,rest⟩ := Fold91.split_code front
  obtain ⟨carry,extra⟩ := Fold91.split_code back
  exact cont walk blocks pick (Route.linked entry) rest carry extra

end ShrincsGolfCandidate.S2769.Machine.Survive.Signer

/-! Interfaces for the remaining F search and four openings.  The shared
reader returns relative to x3.  A hit still needs a twin check before it
can authorize a second read or any signature writes. -/
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node)
open Sr Sr.Packed Sr.UO Sr.UO.Guard.Grid
open Ntt.Pass (w)
open Starts (Parts)
set_option maxRecDepth 8000

structure Reader (im : Image) : Prop where
  code : PartnersAt im
  hit : ∀ s : MachineState, s.pc = hitPC → s.getReg .x3 = 0x6704 →
    Steps im s 2 2 (s.setPC 0x6704)
  lost : ∀ s : MachineState, s.pc = failPC → s.getReg .x3 = 0x6704 →
    Steps im s 2 2 (s.setPC 0x66f8)
  more : ∀ s : MachineState, s.pc = u1P 44 → s.getReg .x3 = 0x6704 →
    Steps im s 1 1 (s.setPC 0x64b8)

def parentF (gd : GoodDigest) (cr : Nat) : Up :=
  ⟨0, htTree 0 gd.pos.nat, gd.pos.leafAt 0, cr, RO_META⟩

def query (gd : GoodDigest) (o : FtsSignP.OwnerOut) (cr : Nat) :=
  let u := gd.pos.uLog
  fullUP (Route.context u gd.pos.nat o.1 (gd.ch.digits 0) (htTree 0 gd.pos.nat) (gd.pos.leafAt 0))
    (accU (skipOK 0) 0 cr) (ftsShape u) (u+3)

abbrev Answer := Option ((VT × VT) × BitVec 256)
def chosen (a b : PSt) (x y : Nat) (ans : BitVec 256) : Answer :=
  if a.twins || b.twins then none else some ((a.pick x,b.pick y),ans)

structure Candidate (u : Nat) (s : MachineState) (a b : PSt) (x y : Nat) : Prop where
  pc : s.pc = 0x6818
  sp : s.getReg .x2 = 0xf90000
  desc : Descriptors u s
  rows : ∃ m n l r, ftsShape u = .join m n l r ∧
    Route.StateAt u s l 2 a ∧ Route.StateAt u s r 3 b ∧
    Even l a ∧ Even r b ∧ Indexed a ∧ Indexed b
  left : x < a.es.length
  right : y < b.es.length
  xl : s.getReg .x24 = w (x+1)
  xr : s.getReg .x25 = w (y+1)

def searchWrites : List (Nat × Nat) :=
  [(0x1000,0x1060),(0x1260,0x1310),(0x4900,0x49b8),(0x40000,0x50000),
   (0x700000,0xb40000),(0xf80000,0xfa0000)]

def SearchSpec (im : Image) : Prop :=
  Reader im → Walk.At im → Route.At im → Guard.Blocks im →
  ∀ {gd o s cr}, WalkReady gd o s → cr < htCarryT 0 → OfferFix (parentF gd cr) s →
    ub s 112 = w (mTop 4) → ub s 120 = w SKIP_K →
    SimRun im s (query gd o cr) 300000000 fun t z c =>
      c.cycles + SFit.sortBelow false (ftsShape gd.pos.uLog) ≤ 300000000 ∧
      MemEqOutside searchWrites s t ∧
      ((t.pc = 0x673c ∧ z = none) ∨ ∃ a b x y ans,
        Candidate gd.pos.uLog t a b x y ∧ z = chosen a b x y ans ∧
        WDigs t ((decodeHWotsTarget 0 cr ans).getD []) (htL 0))

def twinWrites : List (Nat × Nat) :=
  [(0x50000,0x78000),(0x700000,0xb40000),(0xeda000,0xfa0000)]

def TwinsSpec (im : Image) : Prop :=
  CodeAt im 0x3560 CODE_sort → CodeAt im 0x2414 Guard.pickCode →
  ∀ {u s a b x y}, 4 ≤ u → u ≤ 6 → Candidate u s a b x y →
    ∃ t k c, k ≤ c ∧ c ≤ SFit.sortBelow false (ftsShape u) + 20000000 ∧
      Steps im s k c t ∧ MemEqOutside twinWrites s t ∧
      if a.twins || b.twins then t.pc = 0x673c else
        t.pc = 0x6694 ∧ VTAt t 0x60000 (a.pick x) 2 ∧ VTAt t 0x60000 (b.pick y) 3 ∧
        MidAt t (a.pick x) (u+2) 2 ∧ MidAt t (b.pick y) (u+2) 3

def ReadSpec (im : Image) : Prop :=
  ∀ {s : MachineState} {gd : GoodDigest} {q : VT × VT} {g es ds},
    s.pc = 0x6694 → DigMem s gd → PairFAt s 0x60000 gd.pos.uLog q →
    SimRun im s (askFts gd (some (openFts gd q g es,ds))) 1000 fun t y c =>
      c.cycles ≤ 1000 ∧ t.pc = 0x1c48 ∧ y = some (openFts gd q g es,ds) ∧
      MemEqOutside [(0x1000,0x1060),(0x4900,0x49b8)] s t

def fWrites : List (Nat × Nat) :=
  [(slotA 1,slotA 4),(mnodeA 0,mnodeA 6),(0x1a40,0x1a48)]

def FOpenSpec (im : Image) : Prop :=
  ∀ {s : MachineState} {gd : GoodDigest} {q : VT × VT} {g es},
    s.pc = 0x1c48 → DigMem s gd → PairFAt s 0x60000 gd.pos.uLog q →
    NodeAt s (w (slotA 0)) g → (∀ i < 43, NodeAt s (w (slotA (4+i))) (es.getD i 0)) →
    ∃ t k c, k ≤ 100000 ∧ c ≤ 100000 ∧ Steps im s k c t ∧ t.pc = 0x6a48 ∧
      MemEqOutside fWrites s t ∧ FtsInMem t gd (openFts gd q g es)

def topLayer (p : HTPos) (top : Scheme.Top) (ds : List Nat) : LayerOut :=
  let lf := p.leafAt 3
  let path := authPath 3 lf top.pair
  ⟨0,path.2,(List.range (htL 3)).map fun c =>
    Sparse.read (top.cache.getD lf []) c (htWidth 3 c - 1 - ds.getD c 0),path.1,(0,0)⟩

def layers (p : HTPos) (top : Scheme.Top) (w2 w1 w0 : Selected)
    (a2 a1 a0 : Active) (ds : List Nat) (l : Nat) : LayerOut :=
  let o3 := topLayer p top w2.word
  [openLayer p 0 w0 a0 ds,openLayer p 1 w1 a1 w0.word,openLayer p 2 w2 a2 w1.word,o3].getD l o3

structure PathMem (s : MachineState) (p : HTPos) (l : Nat) (o : LayerOut) : Prop where
  ctr : s.getMem (ADDR_CTRS + w (8*l)) = w o.ctr
  nonce : NonceAt s l o.nonce
  rem : W2At s (ADDR_CARRY + w (16*(l+1))) (auth0Strip l (o.path.getD 0 0)).1
  path : ∀ j < pathLen l (p.leafAt l) - 1,
    NodeAt s (w (mnodeA (laySlot p l+j))) (o.path.getD (j+1) 0)

def pathWrites (p : HTPos) : List (Nat × Nat) :=
  [(0x1070,0x1090),(0x10a0,0x10e0),(0x1a20,0x1a40),(mnodeA p.uLog,mnodeA 37),
    (0x40000,0x50000),(0xf80000,0xfa0000)]

def PathsSpec (im : Image) : Prop :=
  CodeAt im 0x61d4 carryCode →
  ∀ {p gd sk msg top x fuel i j cache w2 w1 w0 a2 a1 a0 s} (ds : List Nat),
    Retained p gd sk msg top x fuel i j cache w2 w1 w0 a2 a1 a0 s → s.pc = 0x6a48 →
    ∃ t k c, k ≤ 1000000 ∧ c ≤ 1000000 ∧ Steps im s k c t ∧ t.pc = 0x20f8 ∧
      MemEqOutside (pathWrites gd.pos) s t ∧
      ∀ l < 4, PathMem t gd.pos l (layers gd.pos top w2 w1 w0 a2 a1 a0 ds l)

def chainWrites := [(slotA 47,slotA 133),(0x40000,0x50000),(0xf80000,0xfa0000)]

def ChainsSpec (im : Image) : Prop :=
  ∀ {p gd sk msg top x fuel i j cache w2 w1 w0 a2 a1 a0 s ds},
    Retained p gd sk msg top x fuel i j cache w2 w1 w0 a2 a1 a0 s → s.pc = 0x20f8 →
    WDigs s ds (htL 0) → WotsOK 0 ds →
    ∃ t k c, k ≤ 1000000 ∧ c ≤ 1000000 ∧ Steps im s k c t ∧ t.pc = 0x19dc ∧
      MemEqOutside chainWrites s t ∧
      ∀ l < 4, ∀ b < htL l, NodeAt t (w (slotA (1+htChainOff l+b)))
        ((layers gd.pos top w2 w1 w0 a2 a1 a0 ds l).chains.getD b 0)

def OwnerOK (o : FtsSignP.OwnerOut) :=
  InStep1 o.2.1 ∧ ∀ z ∈ o.2.2, InChain z

def OwnerRange : Prop :=
  ∀ seed gd, PathInv OwnerOK (ftsRoundsM seed gd ROUNDS [])

structure Limits (gd : GoodDigest) (f : FtsOut) (os : Nat → LayerOut) : Prop where
  guard : InStep1 f.guard
  edges : f.edges.length = 46 ∧ ∀ x ∈ f.edges, InChain x
  path : f.path.length = gd.pos.uLog ∧ ∀ x ∈ f.path, InMerkle x
  nonce : f.nonce < mNonce 4
  lengths : ∀ l < 4, (os l).path.length = pathLen l (gd.pos.leafAt l)
  values : ∀ l < 4, ∀ x ∈ (os l).path, InMerkle x
  chains : ∀ l < 4, Range.Opened l (os l)
  ctr : ∀ l < 4, (os l).ctr = 0
  nonces : ∀ l < 4, (os l).nonce < mNonce l

def OpeningBounds : Prop :=
  ∀ {gd : GoodDigest} {o : FtsSignP.OwnerOut} {q : VT × VT} {top : Scheme.Top}
    {w2 w1 w0 : Selected} {a2 a1 a0 : Active} (ds : List Nat),
    OwnerOK o → o.2.2.length = 43 → Guard.FitsPair (gd.pos.uLog+2) (ftsShape gd.pos.uLog) q →
    CacheRange top.cache → FitPair (htShape 3) top.pair →
    FitPair (htShape 2) w2.pair → FitPair (htShape 1) w1.pair → FitPair (htShape 0) w0.pair →
    Range.Valid a2 → Range.Valid a1 → Range.Valid a0 →
    Limits gd (openFts gd q o.2.1 o.2.2) (layers gd.pos top w2 w1 w0 a2 a1 a0 ds)

def FieldsSpec : Prop :=
  ∀ {gd f os r} {s : MachineState}, Limits gd f os → r.toNat < SALT_P →
    FtsInMem s gd f → (∀ l < 4, LayerInMem s gd.pos l (os l)) →
    s.getMem ADDR_R97 = r.extractLsb' 0 64 →
    s.getMem (ADDR_R97+8) = (r.extractLsb' 64 SALT_HI).setWidth 64 →
    W2At s ADDR_CARRY (authTopStrip ((os 3).path.getLastD 0)).1 →
    Encodable (mkSig r gd.pos f os) ∧ (∀ x ∈ sentNodes f os, InMerkle x) ∧
    PackMem s (mkSig r gd.pos f os) (sentNodes f os)

def HeaderSpec (im : Image) : Prop :=
  FieldsSpec → PackSpec im 0x4274 → CodeAt im 0x5114 Loop.Row.scanRankCode →
  ∀ {s : MachineState} {gd f os x fuel i j}, s.pc = 0x19dc → Survive.RodataAt s → RouteTabAt s →
    Resume.Spill s x fuel i j gd.pos → DigMem s gd → Limits gd f os →
    FtsInMem s gd f → (∀ l < 4, LayerInMem s gd.pos l (os l)) →
    ∃ t k c, k ≤ 1000000 ∧ c ≤ 1000000 ∧ Steps im s k c t ∧
      Loop.Done im t (some (encodeSig (mkSig (saltAt (saltSeed x) i) gd.pos f os)))

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node)
open Sr Sr.Packed Sr.UO Sr.UO.Guard.Grid
open Ntt.Pass (w)
open Starts (Parts)
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
variable {p : Parts} {s t : MachineState} {gd : GoodDigest} {o : FtsSignP.OwnerOut} {cr : Nat}

theorem reader (fit : p.Fits) : Reader p.image := by
  have h := (p.link fit).lower.search.retry
  refine ⟨h.offers,?_,?_,?_⟩
  · intro s pc ret
    have run := Sr.UO.Retry.win_exit h pc
    rw [ret] at run
    exact run
  · intro s pc ret
    have run := Sr.UO.Retry.miss_exit h pc
    rw [ret] at run
    exact run
  · intro s pc ret
    exact Sr.UO.Retry.return3 h.again 0xdb4 rfl pc (by rw [ret]; rfl)

theorem sort_site (fit : p.Fits) : CodeAt p.image 0x3560 CODE_sort :=
  (p.link fit).lower.search.sort

def postSearch (gd : GoodDigest) (cr : Nat) (s t : MachineState) (y : Answer) (c : ExecCost) :=
  c.cycles ≤ 320000000 ∧ MemEqOutside (searchWrites ++ twinWrites) s t ∧
  match y with
  | none => t.pc = 0x673c
  | some (q,a) => t.pc = 0x6694 ∧ PairFAt t 0x60000 gd.pos.uLog q ∧
      WDigs t ((decodeHWotsTarget 0 cr a).getD []) (htL 0) ∧
      WotsOK 0 ((decodeHWotsTarget 0 cr a).getD [])

theorem twin_digits {ds : List Nat} (f : MemEqOutside twinWrites s t)
    (h : WDigs s ds (htL 0)) : WDigs t ds (htL 0) := by
  intro i hi
  change i < 21 at hi
  refine (f _ ?_).trans (h i hi)
  unfold ADDR_WOTS_DIGS
  rw [bv_ofNat_add]
  rw [bv_ofNat_toNat_of_lt (by omega)]
  simp [twinWrites]
  omega

theorem msUF (fit : p.Fits) (walk : Walk.At p.image) (route : Route.At p.image)
    (search : SearchSpec p.image) (twins : TwinsSpec p.image)
    (ready : WalkReady gd o s) (hcr : cr < htCarryT 0) (fix : OfferFix (parentF gd cr) s)
    (top : ub s 112 = w (mTop 4)) (skip : ub s 120 = w SKIP_K) :
    SimRun p.image s (query gd o cr) 365000000 (postSearch gd cr s) := by
  obtain ⟨blocks,pick⟩ := guard_blocks fit
  have trial := search (reader fit) walk route blocks ready hcr fix top skip
  refine SimRun.then_steps_var (M := 65000000) (trial.inv (Out.all _)) ?_
  rintro t y cost ⟨⟨bill,frame,h⟩,out⟩ _
  rcases h with ⟨pc,rfl⟩ | ⟨a,b,x,y,ans,cand,rfl,digits⟩
  · exact ⟨0,0,t,by decide,Steps.refl _,by simp [ExecCost.add]; omega,
      fun z hz => frame z (fun r hr => hz r (List.mem_append_left _ hr)),pc⟩
  obtain ⟨u,n,c,bn,bc,st,frame',h⟩ := twins (sort_site fit) pick ready.env.lo ready.env.hi cand
  obtain ⟨_,_,_,_,eq,_⟩ := cand.rows
  have room := Route.room_first ready.env.lo ready.env.hi eq
  have limit : Wk.listBudget gd.pos.uLog ≤ 44415636 := by
    unfold Wk.listBudget
    rw [if_neg (Nat.not_lt.mpr ready.env.lo)]
    split_ifs <;> decide
  refine ⟨n,c,u,by omega,st,by simp only [ExecCost.add]; omega,?_,?_⟩
  · intro z hz
    exact (frame' z (fun r hr => hz r (List.mem_append_right _ hr))).trans
      (frame z (fun r hr => hz r (List.mem_append_left _ hr)))
  · unfold chosen at *
    split at h
    · rename_i hbad
      rw [if_pos hbad]
      exact h
    · rename_i hok
      rw [if_neg hok] at out ⊢
      have pair := out _ (Guard.full_fts gd.pos.nat gd.pos.uLog (htTree 0 gd.pos.nat)
        (gd.pos.leafAt 0) cr o.1 (gd.ch.digits 0)) _ _ rfl
      have acc := out _ (Store.full_acc _ _ _ _) _ _ rfl
      refine ⟨h.1,⟨?_,h.2.1,h.2.2.1,h.2.2.2⟩,twin_digits frame' digits,
        Store.acc_word (by decide : 0 < 4) acc⟩
      rw [eq]
      rw [eq] at pair
      exact pair

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node)
open Sr Sr.Packed Sr.UO Sr.UO.Guard.Grid
open Ntt.Pass (w)
open Starts (Parts)
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
variable {p : Parts} {sk : SecretKey} {msg : Message} {top : Scheme.Top} {x : BitVec 256}
  {fuel i j : Nat} {gd : GoodDigest} {c : PrefixCache} {w2 w1 w0 : Selected} {a2 a1 a0 : Active}
  {s t : MachineState} {o : FtsSignP.OwnerOut}

/-- Transport the two heaps through the final (unchosen-answer) query. -/
def againWrites : List (Nat × Nat) := [(0x1000,0x1060),(0x4900,0x49b8)]

theorem move_tree (frame : MemEqOutside againWrites s t) {k : Nat} {tr : Tr} {v : VT}
    (fit : FFit k tr v) (i : Nat) (size : (i+1)*2^k ≤ 1024)
    (tree : VTAt s 0x60000 v i) (mid : MidAt s v k i) :
    VTAt t 0x60000 v i ∧ MidAt t v k i := by
  have sm : i < 1024 := by
    have := Nat.le_mul_of_pos_right (i+1) (show 0 < 2^k from pow_pos (by decide) _)
    omega
  have node {z} (h : NodeAt s (0x60000 + w (32*i)) z) :
      NodeAt t (0x60000 + w (32*i)) z := by
    change NodeAt _ (BitVec.ofNat 64 0x60000 + BitVec.ofNat 64 (32*i)) _ at h ⊢
    rw [bv_ofNat_add] at h ⊢
    exact FtsSignP.node_frame frame (by omega) (by simp [againWrites]; omega) h
  have cp {z} : NodeAt s (w (0x70000 + 32*i)) z → NodeAt t (w (0x70000 + 32*i)) z :=
    FtsSignP.node_frame frame (by omega) (by simp [againWrites]; omega)
  cases v with
  | low a b m =>
    rw [VTAt] at tree ⊢
    exact ⟨⟨node tree.1,(frame _ (by
      change ∀ r ∈ againWrites, (BitVec.ofNat 64 0x60000 + BitVec.ofNat 64 (32*i+24)).toNat < r.1 ∨
        r.2 ≤ (BitVec.ofNat 64 0x60000 + BitVec.ofNat 64 (32*i+24)).toNat
      rw [bv_ofNat_add,bv_ofNat_toNat_of_lt (by omega)]
      simp [againWrites]; omega)).trans tree.2⟩,cp mid⟩
  | up a l r m =>
    cases k with
    | zero => cases tr <;> simp [FFit] at fit
    | succ k =>
      cases tr with
      | tip => simp [FFit] at fit
      | join _ _ tl tr =>
        rw [FFit] at fit
        rw [VTAt] at tree ⊢
        rw [MidAt] at mid ⊢
        rw [pow_succ,← Nat.mul_assoc] at size
        have left := move_tree frame fit.2.1 (2*i) (by rw [Nat.mul_right_comm] at size; exact (Nat.mul_le_mul_right _ (by omega : 2*i+1 ≤ (i+1)*2)).trans size) tree.2.1 mid.2.1
        have right := move_tree frame fit.2.2 (2*i+1) (by rw [Nat.mul_right_comm] at size; exact (Nat.mul_le_mul_right _ (by omega : 2*i+1+1 ≤ (i+1)*2)).trans size) tree.2.2 mid.2.2
        exact ⟨⟨node tree.1,left.1,right.1⟩,fun h => cp (mid.1 h),left.2,right.2⟩
termination_by v

theorem move_pair {q : VT × VT} (frame : MemEqOutside againWrites s t)
    (pair : PairFAt s 0x60000 gd.pos.uLog q) : PairFAt t 0x60000 gd.pos.uLog q := by
  have lg := FtsSignP.uLog_mem gd.pos
  have lim : 2^(gd.pos.uLog+2) ≤ 256 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show gd.pos.uLog+2 ≤ 8 by omega)
  suffices h : VTAt t 0x60000 q.1 2 ∧ VTAt t 0x60000 q.2 3 ∧ MidAt t q.1 (gd.pos.uLog+2) 2 ∧ MidAt t q.2 (gd.pos.uLog+2) 3 from ⟨pair.fit,h.1,h.2.1,h.2.2⟩
  have fit := pair.fit
  cases eq : ftsShape gd.pos.uLog with
  | tip => rw [eq] at fit; exact False.elim fit
  | join m n l r =>
    rw [eq] at fit
    have a := move_tree frame fit.1 2 (by omega) pair.left pair.mids.1
    have b := move_tree frame fit.2 3 (by omega) pair.right pair.mids.2
    exact ⟨a.1,b.1,a.2,b.2⟩

theorem layers_keep {os : Nat → LayerOut} (frame : MemEqOutside chainWrites s t)
    (path : ∀ l < 4, PathMem s gd.pos l (os l))
    (chain : ∀ l < 4, ∀ b < htL l, NodeAt t (w (slotA (1+htChainOff l+b)))
        ((os l).chains.getD b 0)) :
    ∀ l < 4, LayerInMem t gd.pos l (os l) := by
  intro l hl
  obtain ⟨ctr,nonce,rem,auth⟩ := path l hl
  refine ⟨(frame _ ?_).trans ctr,(frame _ ?_).trans nonce,
    ⟨(frame _ ?_).trans rem.1,(frame _ ?_).trans rem.2⟩,chain l hl,?_⟩
  all_goals try interval_cases l <;> decide
  intro k hk
  have lg := FtsSignP.uLog_mem gd.pos
  have bound : laySlot gd.pos l + k < 64 := by
    interval_cases l <;> simp [laySlot,layLen,pathLen,htHeight] at hk ⊢ <;> omega
  apply FtsSignP.node_frame frame _ _ (auth k hk)
  · unfold mnodeA; omega
  · simp [chainWrites,slotA,mnodeA]; omega

theorem fts_keep {f : FtsOut} (frame : MemEqOutside (pathWrites gd.pos ++ chainWrites) s t)
    (mem : FtsInMem s gd f) : FtsInMem t gd f := by
  have lg := FtsSignP.uLog_mem gd.pos
  have move {n z} (lo : 0x2000 ≤ n) (hi : n+16 < slotA 47 ∨
      mnodeA 0 ≤ n ∧ n+16 < mnodeA gd.pos.uLog) :
      NodeAt s (w n) z → NodeAt t (w n) z := by
    unfold mnodeA slotA at *
    exact FtsSignP.node_frame frame (by omega) (by simp [pathWrites,chainWrites,mnodeA,slotA]; omega)
  refine ⟨move (by decide) (by left; decide) mem.guard,?_,?_,(frame _ ?_).trans mem.nonce⟩
  · intro k hk
    exact move (by unfold slotA; omega) (by left; unfold slotA; omega) (mem.edges k hk)
  · intro k hk
    exact move (by unfold mnodeA; omega) (by right; unfold mnodeA; omega) (mem.path k hk)
  · simp [pathWrites,chainWrites,mnodeA,slotA,ADDR_SMALL_DIGS]
    omega

theorem across {r r' : List (Nat × Nat)} {u : MachineState}
    (a : MemEqOutside r s t) (b : MemEqOutside r' t u) : MemEqOutside (r ++ r') s u :=
  fun z hz => (b z (fun _ hr => hz _ (List.mem_append_right _ hr))).trans
    (a z (fun _ hr => hz _ (List.mem_append_left _ hr)))

def retryCode : List (BitVec 32) := [0x00fa0137,0xa10fe06f]
shrincs_block retryBlock := symRun {} retryCode 0x673c#64 2

theorem retry_run (fit : p.Fits) (hc : CodeAt p.image 0x673c retryCode)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s) (pc : s.pc = 0x673c) :
    ∃ t, Steps p.image s 2 2 t ∧ t.pc = Resume.exitPC 0x45cc 0 ∧ t.getReg .x2 = 0xfa0000 ∧
      Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t :=
  ⟨_,symRun_sound retryBlock hc s pc trivial,rfl,rfl,
    input.keep fit (fun _ _ => rfl) (Winner.digest_keep input.digest (fun _ _ _ => rfl))⟩

theorem opening (limits : OpeningBounds)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s)
    (range : CacheRange top.cache) (ok : OwnerOK o) (len : o.2.2.length = 43)
    {q : VT × VT} (pair : PairFAt t 0x60000 gd.pos.uLog q) (ds : List Nat) :
    Limits gd (openFts gd q o.2.1 o.2.2) (layers gd.pos top w2 w1 w0 a2 a1 a0 ds) := by
  obtain ⟨_,_,_,h2⟩ := input.two.record
  obtain ⟨_,_,_,h1⟩ := input.one.record
  obtain ⟨_,_,_,h0⟩ := input.zero.record
  refine limits ds ok len ?_ range input.saved.heap.fit h2.pair.fit h1.pair.fit h0.pair.fit
    input.two.valid input.one.valid input.zero.valid
  have fit := pair.fit
  unfold Guard.FitsPair
  cases eq : ftsShape gd.pos.uLog <;> rw [eq] at fit <;> exact fit

structure Closing (im : Image) : Prop where
  read : ReadSpec im
  fts : FOpenSpec im
  paths : PathsSpec im
  chains : ChainsSpec im
  header : HeaderSpec im
  carry : CodeAt im 0x61d4 carryCode
  pack : PackSpec im 0x4274
  scanRank : CodeAt im 0x5114 Loop.Row.scanRankCode
  bounds : OpeningBounds
  fields : FieldsSpec

theorem digits_keep {rs : List (Nat × Nat)} {ds : List Nat} (frame : MemEqOutside rs s t)
    (free : ∀ a, 0x1260 ≤ a → a < 0x1310 → ∀ r ∈ rs, a < r.1 ∨ r.2 ≤ a)
    (dig : WDigs s ds (htL 0)) : WDigs t ds (htL 0) := by
  intro l hl
  change l < 21 at hl
  refine (frame _ ?_).trans (dig l hl)
  unfold ADDR_WOTS_DIGS
  rw [bv_ofNat_add,bv_ofNat_toNat_of_lt (by omega)]
  exact free _ (by omega) (by omega)

theorem close_run (fit : p.Fits) (hc : Closing p.image) {q : VT × VT} {ds : List Nat}
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s)
    (pc : s.pc = 0x1c48) (pair : PairFAt s 0x60000 gd.pos.uLog q)
    (guard : NodeAt s (w (slotA 0)) o.2.1)
    (edges : ∀ i < 43, NodeAt s (w (slotA (4+i))) (o.2.2.getD i 0))
    (lim : Limits gd (openFts gd q o.2.1 o.2.2) (layers gd.pos top w2 w1 w0 a2 a1 a0 ds))
    (wd : WDigs s ds (htL 0)) (ok : WotsOK 0 ds) :
    ∃ t k b, k ≤ 3100000 ∧ b ≤ 3100000 ∧ Steps p.image s k b t ∧
      Loop.Done p.image t (some (encodeSig (mkSig (saltAt (saltSeed x) i) gd.pos
        (openFts gd q o.2.1 o.2.2) (layers gd.pos top w2 w1 w0 a2 a1 a0 ds)))) := by
  obtain ⟨v,n₀,b₀,hn₀,hb₀,s₀,pc₀,f₀,mem⟩ :=
    hc.fts pc input.digest pair guard edges
  have iv := input.keep fit (t := v) (by
    intro z hz; apply f₀; simp [fWrites,slotA,mnodeA]; omega)
    (FtsSignP.dig_frame f₀ (by intro a ha hb hd; simp [fWrites,slotA,mnodeA]; omega) input.digest)
  obtain ⟨u,n₁,b₁,hn₁,hb₁,s₁,pc₁,f₁,path⟩ := hc.paths hc.carry ds iv pc₀
  have lg := FtsSignP.uLog_mem gd.pos
  have iu := iv.keep fit (t := u) (by
    intro z hz; apply f₁; simp [pathWrites,mnodeA]; omega)
    (FtsSignP.dig_frame f₁ (by intro a ha hb hd; simp [pathWrites,mnodeA]; omega) iv.digest)
  have dig := digits_keep (across f₀ f₁)
    (by intro a ha hb; simp [fWrites,pathWrites,mnodeA,slotA]; omega) wd
  obtain ⟨z,n₂,b₂,hn₂,hb₂,s₂,pc₂,f₂,chain⟩ := hc.chains iu pc₁ dig ok
  have iz := iu.keep fit (t := z) (by
    intro r hr; apply f₂; simp [chainWrites,slotA]; omega)
    (FtsSignP.dig_frame f₂ (by intro a ha hb hd; simp [chainWrites,slotA]; omega) iu.digest)
  obtain ⟨t,n₃,b₃,hn₃,hb₃,s₃,done⟩ := hc.header hc.fields hc.pack hc.scanRank pc₂
    (p.data_at fit iz.saved.inp.1).2.1 iz.saved.inp.2.2.2 iz.saved.spill iz.digest lim
    (fts_keep (across f₁ f₂) mem) (layers_keep f₂ path chain)
  exact ⟨t,_,_,by omega,by omega,((s₀.trans s₁).trans s₂).trans s₃,done⟩

def carry0 (gd : GoodDigest) (w0 : Selected) :=
  (auth0Strip 0 (sibling gd.pos 0 w0.pair)).2

theorem after_run (fit : p.Fits) (walk : Walk.At p.image) (route : Route.At p.image)
    (search : SearchSpec p.image) (twins : TwinsSpec p.image)
    (retry : CodeAt p.image 0x673c retryCode) (hc : Closing p.image)
    (range : CacheRange top.cache) (ok : OwnerOK o)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s) (ready : WalkReady gd o s)
    (fix : OfferFix (parentF gd (carry0 gd w0)) s)
    (count : ub s 112 = w (mTop 4)) (skip : ub s 120 = w SKIP_K) :
    SimRun p.image s (after sk top x i gd c w2 w1 w0 a2 a1 a0 o) 368101000
      (post p gd sk msg top x fuel i j 323101000) := by
  have bound : carry0 gd w0 < htCarryT 0 := Nat.mod_lt _ (by decide)
  have run := msUF fit walk route search twins ready bound fix count skip
  rw [after]
  refine FtsSignP.passBind run (m₂ := 3101000) ?_ le_rfl
  rintro t y cost ⟨bill,frame,h⟩
  have it := input.keep fit (t := t) (by
    intro z hz; apply frame; simp [searchWrites,twinWrites]; omega)
    (FtsSignP.dig_frame frame (by intro a ha hb hd; simp [searchWrites,twinWrites]; omega) input.digest)
  cases y with
  | none =>
    obtain ⟨v,st,pc,_,iv⟩ := retry_run fit retry it h
    simp only [Option.map_none,askFts,pure_bind]
    refine (SimRun.of_steps_val _ st).conseq (by decide) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨by simp only [ExecCost.add]; omega,0,by decide,c,rfl,pc,iv.saved,iv.pending⟩
  | some val =>
    obtain ⟨q,a⟩ := val
    let ds := (decodeHWotsTarget 0 (carry0 gd w0) a).getD []
    change t.pc = 0x6694 ∧ PairFAt t 0x60000 gd.pos.uLog q ∧ WDigs t ds (htL 0) ∧ WotsOK 0 ds at h
    obtain ⟨pc,pair,wd,valid⟩ := h
    have lim := opening hc.bounds input range ok ready.size pair ds
    have read := hc.read (g := o.2.1) (es := o.2.2) (ds := ds) pc it.digest pair
    refine FtsSignP.passBind read (m₂ := 3100000) ?_ le_rfl
    rintro u z b ⟨price,site,rfl,mem⟩
    change MemEqOutside againWrites t u at mem
    have iu := it.keep fit (t := u) (by intro z hz; apply mem; simp [againWrites]; omega)
      (FtsSignP.dig_frame mem (by intro a ha hb hd; simp [againWrites]; omega) it.digest)
    have node {n a} (lo : 0x2000 ≤ n) (hi : n+16 < 0x3000) :
        NodeAt s (w n) a → NodeAt u (w n) a :=
      FtsSignP.node_frame (across frame mem) (by omega)
        (by simp [searchWrites,twinWrites,againWrites]; omega)
    obtain ⟨v,k,r,steps,cycles,st,done⟩ := close_run fit hc iu site (move_pair mem pair)
      (node (by decide) (by decide) ready.guard)
      (fun l hl => node (by unfold slotA; omega) (by unfold slotA; omega) (ready.edges l hl))
      lim (digits_keep mem (by intro n hn hm; simp [againWrites]; omega) wd) valid
    simp only [signTopM,Sparse.openM,pure_bind]
    refine (SimRun.of_steps_val _ st).conseq steps ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨by simp only [ExecCost.add]; omega,done⟩

/-- The prologue occupies the old descriptor entry. The 52-word descriptor
builder runs at 0x6744 and then jumps back to the original walk entry. -/
def args : List (BitVec 32) :=
  [0x01000eb7,0xa70e8e93,0x0001a337,0x03833e03,0x00001337,0x0e033603,
   0x00965593,0x0e833503,0x00c51513,0x00450513,0x00114f37,0xd1ff0f13]
def init : List (BitVec 32) :=
  [0x00005db7,0x900d8d93,0x00d00f93,0x00adb023,0x00bdb423,0x020db823,
   0x020dbc23,0x07cdb023,0x07ddb423,0x07edb823,0x07fdbc23,0x5740006f]
def setup := args ++ init
def back : List (BitVec 32) := [0xa31ff06f]

shrincs_block argsBlock := symRun {} args 0x6174#64 12
shrincs_block initBlock := symRun { noAlias := true } init 0x61a4#64 12
shrincs_block backBlock := symRun {} back 0x6814#64 1

structure Packet (s : MachineState) (gd : GoodDigest) (win : Selected) : Prop where
  fix : OfferFix (parentF gd (carry0 gd win)) s
  count : ub s 112 = w (mTop 4)
  skip : ub s 120 = w SKIP_K

theorem setup_run (fit : p.Fits) (hc : CodeAt p.image 0x6174 setup)
    (pc : s.pc = 0x6174) (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s) :
    ∃ t, Steps p.image s 24 24 t ∧ t.pc = 0x6744 ∧ t.getReg .x2 = s.getReg .x2 ∧
      MemEqOutside [(UB,UB+128)] s t ∧ Packet t gd w0 := by
  obtain ⟨front,tail⟩ := Fold91.split_code hc
  have ro := (p.data_at fit input.saved.inp.1).2.1
  have pos : s.getMem 0x10e0 = w gd.pos.nat := input.digest.pos
  have leaf : s.getMem 0x10e8 = w (gd.pos.leafAt 0) := input.digest.leaf 0 (by decide)
  have bound : gd.pos.leafAt 0 < 512 := gd.pos.lf0.isLt
  have hdr : (s.getMem 0x10e8 <<< 12) + w 4 = w (4 + gd.pos.leafAt 0*2^12) := by
    rw [leaf,w,w,w,bv_shl_ofNat_eq _ _ (by decide) (by omega),bv_ofNat_add,Nat.add_comm]
  have tree : s.getMem 0x10e0 >>> 9 = w (htTree 0 gd.pos.nat) := by
    rw [pos,w,bv_shr_ofNat_eq _ _ (Short.pos_lt gd.pos)]; rfl
  have first := symRun_sound argsBlock front s pc (by simp only [Result.obligs,argsBlock.res,Oblig.all])
  let v := argsBlock.res.toState s
  have run := symRun_sound initBlock tail v rfl (by simp only [Result.obligs,initBlock.res,Oblig.all])
  let u := initBlock.res.toState v
  have m : MemEqOutside [(UB,UB+128)] s u := by
    intro z h
    have low : z.toNat < UB ∨ UB+128 ≤ z.toNat := h _ (List.mem_cons_self ..)
    rw [show u = initBlock.res.toState v by rfl,Result.toState,SymState.toState_getMem,memEval_eq_of_ne]
    · rfl
    intro kv he
    simp only [initBlock.res,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro eq <;> subst z <;>
      simp only [Addr.eval] at low <;> revert low <;> decide
  refine ⟨u,first.trans run,rfl,rfl,m,⟨hdr,tree,rfl,rfl,input.carry,rfl,rfl,?_⟩,rfl,rfl⟩
  apply Link.ro_frame ro m
  simp [UB,RO_FOLD_ODD]

theorem Packet.keep (pack : Packet s gd w0) (mem : ∀ k, k ≤ 120 → ub t k = ub s k)
    (ro : Survive.RodataAt t) : Packet t gd w0 :=
  ⟨⟨(mem 0 (by decide)).trans pack.fix.hd,(mem 8 (by decide)).trans pack.fix.tree,
    (mem 48 (by decide)).trans pack.fix.z6,(mem 56 (by decide)).trans pack.fix.z7,
    (mem 96 (by decide)).trans pack.fix.cr,(mem 104 (by decide)).trans pack.fix.m,
    pack.fix.addr,ro⟩,(mem 112 (by decide)).trans pack.count,(mem 120 le_rfl).trans pack.skip⟩

theorem enter_run (fit : p.Fits) (prep : CodeAt p.image 0x6174 setup)
    (grid : CodeAt p.image 0x6744 Sr.UO.Guard.Grid.code) (jump : CodeAt p.image 0x6814 back)
    (walk : Walk.At p.image)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t)
    (out : FtsSignP.Ready s t gd o) :
    ∃ z n, n ≤ 161007 ∧ Steps p.image t n n z ∧
      Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 z ∧ WalkReady gd o z ∧ Packet z gd w0 := by
  have lg := FtsSignP.uLog_mem gd.pos
  have hu : 4 ≤ gd.pos.uLog := by omega
  have hv : gd.pos.uLog ≤ 6 := by omega
  obtain ⟨_,_,dg,_⟩ := search_inputs fit input out
  obtain ⟨a,init,site,sp,mem,packet⟩ := setup_run fit prep out.pos input
  have ia := input.keep fit (t := a) (by intro q hq; apply mem; simp [UB]; omega)
    (FtsSignP.dig_frame mem (by intro n h1 h2 h3; simp [UB]; omega) input.digest)
  obtain ⟨u,run,pc,b⟩ := Sr.UO.Guard.Grid.run grid site hu hv ia.digest.uLog
    (f_loaded fit ia.saved.inp.1 lg)
  have last := symRun_sound backBlock jump u pc trivial
  let v := backBlock.res.toState u
  have frame : MemEqOutside ([(UB,UB+128)] ++ writes) t v := across mem b.frame
  have built : Built v v gd.pos.uLog := by
    refine ⟨?_,b.clear,rfl,fun _ _ => rfl⟩
    intro d hd z hz
    have lim := (Nat.pow_le_pow_right (by decide : 0 < 2) hd).trans (width hu hv).1
    rw [pow_succ] at lim
    exact (b.rows d hd z hz).keep (fun _ _ _ => rfl) (by omega)
  have node {n : Nat} {y : Node}
      (bound : n+16 < 0x4900 ∨ 0x50000 ≤ n ∧ n+16 < 0x9e0000) :
      NodeAt t (w n) y → NodeAt v (w n) y :=
    FtsSignP.node_frame frame (by omega) (by simp [writes,UB]; omega)
  have iv := input.keep fit (t := v) (by intro q hq; apply frame; simp [writes,UB]; omega)
    (FtsSignP.dig_frame frame (by intro n h1 h2 h3; simp [writes,UB]; omega) input.digest)
  have ready : SearchReady gd o v := by
    refine ⟨rfl,b.sp.trans (sp.trans out.stack),built.descriptors hu hv,built.tree hu hv,?_,?_,
      out.length,node (by decide) out.guard,out.size,fun k hk =>
        node (by unfold slotA; omega) (out.edges k hk),built.rows,built.clear⟩
    · intro d hd
      refine ⟨(dg d hd).1,(frame _ ?_).trans (dg d hd).2⟩
      interval_cases d <;> simp [writes,w,UB]
    · intro k hk
      have le := (Guard.guard_room hu (by omega)).2.2.2.2.2.2.1
      change 0xc0000 + 64*(8*gd.pos.U) ≤ 0xc8000 at le
      have := out.length
      exact ⟨node (by omega) (out.tops k hk).1,node (by omega) (out.tops k hk).2⟩
  obtain ⟨z,go,frame',iz,hz⟩ := walk_entry_frame fit walk iv ready
  have price := charge_le hu hv
  refine ⟨z,24 + Sr.UO.Guard.Grid.charge gd.pos.uLog + 1 + 10,by omega,((init.trans run).trans last).trans go,
    iz,hz,packet.keep ?_ (p.data_at fit iz.saved.inp.1).2.1⟩
  intro k hk
  have fresh : MemEqOutside writes a v := b.frame
  apply across fresh frame'
  rw [bv_ofNat_toNat_of_lt (by unfold UB; omega)]
  simp [writes,UB]; omega

structure Sites (im : Image) : Prop where
  prep : CodeAt im 0x6174 setup
  grid : CodeAt im 0x6744 Sr.UO.Guard.Grid.code
  jump : CodeAt im 0x6814 back
  walk : Walk.At im
  route : Route.At im
  search : SearchSpec im
  twins : TwinsSpec im
  retry : CodeAt im 0x673c retryCode
  close : Closing im
  owner : OwnerRange

open ShrincsGolfCandidate.S2795 (skSeedOf)
open ShrincsGolfCandidate.S2795.Machine.RodInit (seed_lo seed_hi)

theorem run_sites (fit : p.Fits) (sites : Sites p.image)
    (range : CacheRange top.cache) (ok : OwnerOK o)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t)
    (out : FtsSignP.Ready s t gd o) :
    SimRun p.image t (after sk top x i gd c w2 w1 w0 a2 a1 a0 o) 457838617
      (post p gd sk msg top x fuel i j 346399206) := by
  obtain ⟨z,n,hn,st,iz,ready,packet⟩ :=
    enter_run fit sites.prep sites.grid sites.jump sites.walk input out
  have done := after_run fit sites.walk sites.route sites.search sites.twins sites.retry sites.close
    range ok iz ready packet.fix packet.count packet.skip
  have enough : n + 368101000 ≤ 457838617 := (Nat.add_le_add_right hn 368101000).trans (by decide)
  refine (SimRun.steps_then st done).conseq enough ?_
  rintro u y b ⟨bill,⟨le,result⟩,_,rfl⟩ _
  exact ⟨(Nat.add_le_add hn le).trans (by decide),result⟩

-- Keep the oracle rounds folded while projecting their path invariant.
attribute [local irreducible] ShrincsGolfCandidate.S2795.Scheme.seqM ftsRoundsM ftsMergeRowM last
theorem suffix_run (fit : p.Fits) (hc : FtsSignP.At p.image)
    (hO : FtsSignP.OwnerRun p.image) (hP : FtsSignP.RowRun p.image)
    (sites : Sites p.image) : Suffix p := by
  intro sk msg top x fuel i j gd c w2 w1 w0 a2 a1 a0 s range total cap input
  have inp := input.saved.inp
  have sd : SkSeedInMem s (skSeedOf sk) :=
    ⟨(inp.2.1 2 (by decide)).trans (seed_lo sk),(inp.2.1 3 (by decide)).trans (seed_hi sk)⟩
  have call := FtsSignP.rounds_run hc hO hP input.pc (p.data_at fit inp.1).2.1 input.digest sd
  rw [last_eq]
  refine FtsSignP.passBind (call.inv (sites.owner (skSeedOf sk) gd)) (m₂ := 457838617) ?_ (by decide)
  rintro t o k ⟨⟨out,_,cy⟩,ok⟩
  refine (run_sites fit sites range ok (retain fit input out) out).conseq le_rfl ?_
  rintro u y b ⟨hy,h⟩ _
  exact ⟨(Nat.add_le_add cy hy).trans (by decide),h⟩

/-- The caller owns all placement decisions. No helper needs another
helper's code or a specific implementation for a different slot. -/
structure Blocks where
  search : List (BitVec 32)
  twins : List (BitVec 32)
  reread : List (BitVec 32)
  fOpen : List (BitVec 32)
  paths : List (BitVec 32)
  chains : List (BitVec 32)
  header : List (BitVec 32)
  hs : search.length ≤ 17
  ht : twins.length ≤ 112
  hr : reread.length ≤ 25
  hf : fOpen.length ≤ 46
  hp : paths.length ≤ 89
  hc : chains.length ≤ 92
  hh : header.length ≤ 69
  hd : header ++ [19,19,19] = ShrincsGolfCandidate.S2769.Machine.DpBoot.hdrWords
  hw : chains = Sr.UO.Retry.chainsWords

namespace Blocks
open Survive.Signer (pad pad_length)
variable (b : Blocks)

def body := pad 17 b.search ++ (pad 2 retryCode ++
    (pad 53 (Sr.UO.Guard.Grid.code ++ back) ++ b.twins))

/-- The first 119 words of `Route.code` hold every linked routine; its last 25 words were
never-executed padding and now hold `reread`. -/
def route := Route.code.take 119 ++ pad 25 b.reread

/-- The 28 padding words after `setup` now hold `carryCode`. -/
def gap := Signer.fGap FtsSignP.prepareCode FtsSignP.ownerCode
    (pad 52 (setup ++ carryCode) ++ (Walk.code ++ (b.route ++ b.body)))

def tail := pad 89 b.paths
def parts := Signer.parts b.gap b.tail b.fOpen

theorem route_length : b.route.length = 144 := by
  rw [route,List.length_append,pad_length b.hr]
  rfl

theorem gridFits : (Sr.UO.Guard.Grid.code ++ back).length ≤ 53 := by
  rw [List.length_append,Sr.UO.Guard.Grid.length]; decide

theorem length : b.gap.length = 1351 := by
  apply Signer.fGap_length FtsSignP.prepare_fits FtsSignP.owner_fits
  rw [List.length_append,pad_length (by decide : (setup ++ carryCode).length ≤ 52),List.length_append,
    Walk.length,List.length_append,b.route_length,body,List.length_append,pad_length b.hs,
    List.length_append,pad_length (by decide : retryCode.length ≤ 2),List.length_append,
    pad_length gridFits]
  have := b.ht
  omega

theorem tail_length : b.tail.length = 89 := by
  rw [tail,pad_length b.hp]

theorem limit : b.tail.length = 89 := b.tail_length

theorem size : b.parts.image.byteSize = 26032 := by
  rw [parts,Signer.parts_size b.length b.limit,b.tail_length]

structure Proofs : Prop where
  search : ∀ {im : Image}, CodeAt im 0x66f8 b.search → SearchSpec im
  twins : ∀ {im : Image}, CodeAt im 0x6818 b.twins → TwinsSpec im
  reread : ∀ {im : Image}, CodeAt im 0x6694 b.reread → ReadSpec im
  fOpen : ∀ {im : Image}, CodeAt im 0x1c48 b.fOpen → FOpenSpec im
  paths : ∀ {im : Image}, CodeAt im 0x6a48 b.paths → PathsSpec im
  chains : ∀ {im : Image}, CodeAt im 0x20f8 b.chains → ChainsSpec im
  header : ∀ {im : Image}, CodeAt im 0x19dc b.header → HeaderSpec im
  bounds : OpeningBounds
  fields : FieldsSpec
  range : OwnerRange

open Fold91 (split_code)

/-- The linked addresses are independent of all ten behavioral proofs. -/
structure TailAt (im : Image) : Prop where
  carry : CodeAt im 0x61d4 carryCode
  reread : CodeAt im 0x6694 b.reread
  fOpen : CodeAt im 0x1c48 b.fOpen
  paths : CodeAt im 0x6a48 b.paths
  chains : CodeAt im 0x20f8 b.chains
  header : CodeAt im 0x19dc b.header
  pack : CodeAt im 0x4274 packCode

/-- Carry and reread are placed by the gap, fOpen by the batch hole, the packer by the runtime prefix. -/
theorem tail_at {im : Image} (h : CodeAt im 0x6a48 b.tail) (carry : CodeAt im 0x61d4 carryCode)
    (read : CodeAt im 0x6694 b.reread) (fo : CodeAt im 0x1c48 b.fOpen) (pk : CodeAt im 0x4274 packCode)
    (hd : CodeAt im 0x19dc b.header) (ch : CodeAt im 0x20f8 b.chains) : b.TailAt im :=
  ⟨carry,read,fo,(split_code h).1,ch,hd,pk⟩

/-- Yukon, signer S: the chains block sits in the lower search's old walk words at 0x20f8. -/
theorem chains_at (fit : b.parts.Fits) : CodeAt b.parts.image 0x20f8 b.chains := by
  rw [b.hw]
  exact (b.parts.link fit).lower.search.retry.chains

/-- Yukon, signer B: the header is the first 69 of the 72 words at 0x19dc. -/
theorem header_at (fit : b.parts.Fits) : CodeAt b.parts.image 0x19dc b.header := by
  have h := ShrincsGolfCandidate.S2769.Machine.Survive.Starts.Parts.hdr_tail_at (p := b.parts) fit
  rw [← b.hd] at h
  exact (split_code h).1

theorem close_sites (proof : b.Proofs) {im : Image} (h : CodeAt im 0x6a48 b.tail)
    (ch : CodeAt im 0x20f8 b.chains)
    (pk : CodeAt im 0x4274 packCode) (hd : CodeAt im 0x19dc b.header)
    (scanRank : CodeAt im 0x5114 Loop.Row.scanRankCode)
    (carry : CodeAt im 0x61d4 carryCode) (read : CodeAt im 0x6694 b.reread)
    (fo : CodeAt im 0x1c48 b.fOpen)
    (hole : CodeAt im 0x651c ShrincsGolfCandidate.S2769.Machine.hlpMuladd)
    (varHole : CodeAt im 0x1e94 ShrincsGolfCandidate.S2769.Machine.hlpEmitVar)
    (helpers : CodeAt im 0x1afc ShrincsGolfCandidate.S2769.Machine.DpBoot.packTail)
    (last : CodeAt im 0x252c ShrincsGolfCandidate.S2769.Machine.DpBoot.packLast)
    (mid : CodeAt im 0x20b0 ShrincsGolfCandidate.S2769.Machine.DpBoot.packMid)
    (zero : CodeAt im 0x15dc ShrincsGolfCandidate.S2769.Machine.DpBoot.zeroWords) : Closing im := by
  have hzq : CodeAt im (0x4274#64 - BitVec.ofNat 64 (4 * 2854)) packZero := by
    rw [show (0x4274#64 : Word) - BitVec.ofNat 64 (4 * 2854) = 0x15dc#64 from by decide,
      show packZero = ShrincsGolfCandidate.S2769.Machine.DpBoot.zeroWords from by decide]
    exact zero
  have hqa : CodeAt im (0x4274#64 - BitVec.ofNat 64 (4 * 2161)) packQuadsA := by
    rw [show (0x4274#64 : Word) - BitVec.ofNat 64 (4 * 2161) = 0x20b0#64 from by decide,
      show packQuadsA = ShrincsGolfCandidate.S2769.Machine.DpBoot.packMid from by decide]
    exact mid
  have l := b.tail_at h carry read fo pk hd ch
  have htl : CodeAt im (0x4274#64 - BitVec.ofNat 64 (4 * 1874)) packTail6 := by
    rw [show (0x4274#64 : Word) - BitVec.ofNat 64 (4 * 1874) = 0x252c#64 from by decide,
      show packTail6 = ShrincsGolfCandidate.S2769.Machine.DpBoot.packLast from by decide]
    exact last
  have hhlp : CodeAt im (0x4274#64 - BitVec.ofNat 64 (4 * 2526)) packHelpers := by
    rw [show (0x4274#64 : Word) - BitVec.ofNat 64 (4 * 2526) = 0x1afc#64 from by decide,
      show packHelpers = ShrincsGolfCandidate.S2769.Machine.DpBoot.packTail from by decide]
    exact helpers
  have hmul : CodeAt im (0x4274#64 + BitVec.ofNat 64 (4 * 2218))
      ShrincsGolfCandidate.S2769.Machine.hlpMuladd :=
    (by rwa [show (0x4274#64 : Word) + BitVec.ofNat 64 (4 * 2218) = 0x651c#64 from by decide])
  have hvar : CodeAt im (0x4274#64 - BitVec.ofNat 64 (4 * 2296))
      ShrincsGolfCandidate.S2769.Machine.hlpEmitVar :=
    (by rwa [show (0x4274#64 : Word) - BitVec.ofNat 64 (4 * 2296) = 0x1e94#64 from by decide])
  exact ⟨proof.reread l.reread,proof.fOpen l.fOpen,proof.paths l.paths,proof.chains l.chains,
    proof.header l.header,l.carry,pack_run l.pack hhlp htl hqa hmul hvar hzq,scanRank,proof.bounds,proof.fields⟩

structure GapAt (im : Image) : Prop where
  controller : FtsSignP.At im
  prepare : CodeAt im 0x5614 FtsSignP.prepareCode
  owner : CodeAt im 0x5cb4 FtsSignP.ownerCode
  init : CodeAt im 0x6174 setup
  walk : Walk.At im
  route : Route.At im
  search : CodeAt im 0x66f8 b.search
  retry : CodeAt im 0x673c retryCode
  grid : CodeAt im 0x6744 Sr.UO.Guard.Grid.code
  jump : CodeAt im 0x6814 back
  twins : CodeAt im 0x6818 b.twins
  carry : CodeAt im 0x61d4 carryCode
  reread : CodeAt im 0x6694 b.reread

/-- `Route.linked` reads only the first 119 words of `Route.code`. -/
theorem route_head {im : Image} (hc : CodeAt im 0x64b8 (Route.code.take 119)) : Route.At im :=
  ⟨⟨CodeAt.sub hc 0 2 (by decide),CodeAt.sub hc 2 5 (by decide),CodeAt.sub hc 7 3 (by decide),
    CodeAt.sub hc 40 4 (by decide),CodeAt.sub hc 44 3 (by decide),CodeAt.sub hc 47 2 (by decide),
    CodeAt.sub hc 49 14 (by decide),CodeAt.sub hc 63 1 (by decide),CodeAt.sub hc 64 2 (by decide)⟩,
   CodeAt.sub hc 10 2 (by decide),CodeAt.sub hc 12 1 (by decide),CodeAt.sub hc 13 12 (by decide),
   CodeAt.sub hc 66 2 (by decide),CodeAt.sub hc 68 3 (by decide),CodeAt.sub hc 71 1 (by decide),
   CodeAt.sub hc 72 17 (by decide),CodeAt.sub hc 89 8 (by decide),CodeAt.sub hc 97 8 (by decide),
   ⟨CodeAt.sub hc 105 4 (by decide),CodeAt.sub hc 109 1 (by decide),CodeAt.sub hc 110 8 (by decide)⟩,
   CodeAt.sub hc 118 1 (by decide),
   (by
     have h : ((Route.code.take 119).drop 25).take 15 = ShrincsGolfCandidate.S2769.Machine.hlpMuladd := rfl
     have hc' := CodeAt.sub hc 25 15 (by decide)
     rw [h] at hc'
     convert hc' using 2
     decide)⟩

theorem gap_at {im : Image} (front : CodeAt im 0x54bc b.gap) : b.GapAt im := by
  obtain ⟨hc,prep,own,code⟩ := Signer.fGap_linked FtsSignP.prepare_fits FtsSignP.owner_fits front
  obtain ⟨init,code⟩ := split_code code
  rw [Fold91.next,pad_length (by decide : (setup ++ carryCode).length ≤ 52)] at code
  obtain ⟨walk,code⟩ := split_code code
  rw [Fold91.next,Walk.length] at code
  obtain ⟨route,code⟩ := split_code code
  rw [Fold91.next,b.route_length] at code
  change CodeAt im 0x66f8 b.body at code
  obtain ⟨search,code⟩ := split_code code
  rw [Fold91.next,pad_length b.hs] at code
  obtain ⟨retry,code⟩ := split_code code
  rw [Fold91.next,pad_length (by decide : retryCode.length ≤ 2)] at code
  obtain ⟨table,twins⟩ := split_code code
  rw [Fold91.next,pad_length gridFits] at twins
  obtain ⟨grid,jump⟩ := split_code (split_code table).1
  obtain ⟨setupAt,carryAt⟩ := split_code (split_code init).1
  obtain ⟨head,hole⟩ := split_code route
  change CodeAt im 0x6694 (pad 25 b.reread) at hole
  exact ⟨hc,prep,own,setupAt,Walk.linked walk,route_head head,
    (split_code search).1,(split_code retry).1,grid,jump,twins,carryAt,(split_code hole).1⟩

theorem linked_control : Resume.At b.parts.image 0x45cc ∧
    b.GapAt b.parts.image ∧ b.TailAt b.parts.image := by
  have fit : b.parts.Fits := Signer.parts_fit b.length b.limit
  have len : (Resume.code ++ (Row.body ++ b.gap)).length = 2092 := by
    rw [List.length_append,List.length_append,Row.body_length,b.length]
    rfl
  have entry : Release.entry Signer.signerPrefix = 0x43ac := by
    rw [Release.entry,Fold91.next,Signer.signerPrefix_length]
    rfl
  obtain ⟨_,_,_,_,_,_,mid,rest,_⟩ :=
    Signer.linked_attempt fit Signer.signerPrefix _ b.tail len rfl 0xf28
      (by change decodeInstruction (0x7290006f : BitVec 32) = _; rfl) (by rw [entry]; rfl)
  rw [entry] at mid rest
  obtain ⟨resume,rows⟩ := split_code mid
  obtain ⟨_,gap⟩ := split_code rows
  rw [Fold91.next,Row.body_length] at gap
  have g := b.gap_at gap
  have fo := Signer.parts_batch_at (gap := b.gap) (tail := b.tail) (fOpen := b.fOpen) fit
    (by have := b.hf; omega)
  exact ⟨Resume.placed resume,g,b.tail_at rest g.carry g.reread fo
    (Signer.parts_pack_at (gap := b.gap) (tail := b.tail) (fOpen := b.fOpen) fit) (b.header_at fit)
    (b.chains_at fit)⟩

theorem linked : b.GapAt b.parts.image ∧ b.TailAt b.parts.image :=
  b.linked_control.2

/-- Check the linked F query as soon as both search routines are available. -/
theorem query_run {cr : Nat}
    (search : CodeAt b.parts.image 0x66f8 b.search → SearchSpec b.parts.image)
    (twins : CodeAt b.parts.image 0x6818 b.twins → TwinsSpec b.parts.image)
    (ready : WalkReady gd o s) (hcr : cr < htCarryT 0) (fix : OfferFix (parentF gd cr) s)
    (top : ub s 112 = w (mTop 4)) (skip : ub s 120 = w SKIP_K) :
    SimRun b.parts.image s (query gd o cr) 365000000 (postSearch gd cr s) := by
  have l := b.linked.1
  exact msUF (Signer.parts_fit b.length b.limit) l.walk l.route
    (search l.search) (twins l.twins) ready hcr fix top skip

theorem suffix (proof : b.Proofs)
    (scanRank : CodeAt b.parts.image 0x5114 Loop.Row.scanRankCode)
    (front : CodeAt b.parts.image 0x54bc b.gap) (tail : CodeAt b.parts.image 0x6a48 b.tail) :
    Suffix b.parts := by
  have l := b.gap_at front
  have fit : b.parts.Fits := Signer.parts_fit b.length b.limit
  have fo := Signer.parts_batch_at (gap := b.gap) (tail := b.tail) (fOpen := b.fOpen) fit
    (by have := b.hf; omega)
  exact @suffix_run b.parts fit l.controller (FtsSignP.owner_run l.owner)
    (FtsSignP.prepare_run l.prepare) ⟨l.init,l.grid,l.jump,l.walk,l.route,proof.search l.search,
      proof.twins l.twins,l.retry,b.close_sites proof tail (b.chains_at fit)
        (Signer.parts_pack_at (gap := b.gap) (tail := b.tail) (fOpen := b.fOpen) fit) (b.header_at fit)
        scanRank l.carry l.reread fo l.route.hole
        (ShrincsGolfCandidate.S2769.Machine.Survive.Starts.Parts.unrank_tail_at (p := b.parts) fit)
        (ShrincsGolfCandidate.S2769.Machine.Survive.Starts.Parts.pack_tail_at (p := b.parts) fit)
        (ShrincsGolfCandidate.S2769.Machine.Survive.Starts.Parts.last_tail_at (p := b.parts) fit)
        (ShrincsGolfCandidate.S2769.Machine.Survive.Starts.Parts.mid_tail_at (p := b.parts) fit)
        (ShrincsGolfCandidate.S2769.Machine.Survive.Starts.Parts.zero_tail_at (p := b.parts) fit),proof.range⟩

theorem simulation (proof : b.Proofs) {imgs : Program → Image} (image : imgs .sign = b.parts.image) :
    Signer.Simulation imgs :=
  Signer.simulate_of_suffix b.length b.limit image (b.suffix proof)

theorem sign_ok (proof : b.Proofs) {imgs : Program → Image} (image : imgs .sign = b.parts.image) :
    Top.ProgOkP layout69 imgs .sign :=
  (b.simulation proof image).ok

end Blocks
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
