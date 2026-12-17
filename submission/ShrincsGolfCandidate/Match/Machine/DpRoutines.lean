-- Modified 2026-12-17 (Yukon, link R2 = our P5 ported): two sign boot routines moved into unreachable holes; base Yukon link R1 on PiHiker PR 993 (d06764f3), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link R1 = our P1 ported): never-executed sign nops filled with relocated code; base PiHiker PR 993 (d06764f3), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- PiHiker, 2026-12-16. Share the signer conversion loop and fit two startup routines in the released slots.
-- PiHiker, 2026-12-16. Pack the route operands into a single LUI and share the decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
import ShrincsGolfCandidate.Match.Machine.DpCells

/-! # Shared sliding sum and block transfer routines -/

namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

def exitScanCode : List (BitVec 32) := [0x00018067#32]
shrincs_block exitScanBlock := symRun {} exitScanCode 0x243c#64 2

def setRowCode : List (BitVec 32) := [0x00058413#32, 0x000016b7#32, 0x00d586b3#32, 0x00068593#32, 0x1bc00713#32, 0x00000793#32, 0x568001ef#32]
shrincs_block setRowBlock := symRun {} setRowCode 0x1e94#64 8

def takeRowCode : List (BitVec 32) := [0x00058413#32]
shrincs_block takeRowBlock := symRun {} takeRowCode 0x1eb0#64 2

def setCopyCode : List (BitVec 32) := [0xff840613#32, 0x00063783#32, 0x00048693#32, 0x00050713#32, 0x550001ef#32]
shrincs_block setCopyBlock := symRun {} setCopyCode 0x1eb4#64 6

def copyExitCode : List (BitVec 32) := [0x00068493#32, 0x00008067#32]
shrincs_block copyExitBlock := symRun {} copyExitCode 0x1ec8#64 3

/-- Link R2 (our P5): the scan loop and its return sit in the spare guard words at 0x2414, the
row, emit and copy entries in the padding after the unrank routine at 0x1e94. -/
def scanHole := scanCode ++ exitScanCode
def rowCode := setRowCode ++ takeRowCode ++ setCopyCode ++ copyExitCode

structure Engine (im : Image) : Prop where
  scan : CodeAt im 0x2414 scanCode
  exit : CodeAt im 0x243c exitScanCode
  row : CodeAt im 0x1e94 setRowCode
  take : CodeAt im 0x1eb0 takeRowCode
  copy : CodeAt im 0x1eb4 setCopyCode
  done : CodeAt im 0x1ec8 copyExitCode

theorem scanHole_length : scanHole.length = 11 := by rfl
theorem rowCode_length : rowCode.length = 15 := by rfl

variable {im : Image}

theorem engine (hs : CodeAt im 0x2414 scanHole) (hr : CodeAt im 0x1e94 rowCode) : Engine im :=
  ⟨CodeAt.sub hs 0 10 (by decide),CodeAt.sub hs 10 1 (by decide),
   CodeAt.sub hr 0 7 (by decide),CodeAt.sub hr 7 1 (by decide),
   CodeAt.sub hr 8 5 (by decide),CodeAt.sub hr 13 2 (by decide)⟩

theorem negEight {a : Nat} (lo : 8 ≤ a) :
    W a + 0xfffffffffffffff8#64 = W (a-8) := by
  have eq : W a = W (a-8) + 8#64 := by
    unfold W
    rw [bv_ofNat_add (a-8) 8,Nat.sub_add_cancel lo]
  rw [eq,BitVec.add_assoc]
  exact BitVec.add_zero _

theorem copy_start (hc : Engine im) {s : MachineState} {a d n : Nat}
    (hp : s.pc = 0x1eb4) (ha : s.getReg .x8 = W a) (hd : s.getReg .x9 = W d)
    (hn : s.getReg .x10 = W n) (aa : a%8=0) (lo : 8 ≤ a) (hi : a ≤ MEMORY_BYTES) :
    ∃ u, Steps im s 5 5 u ∧ u.pc = 0x2414 ∧ u.getReg .x3 = 0x1ec8 ∧
      u.getReg .x1 = s.getReg .x1 ∧ u.getReg .x11 = s.getReg .x11 ∧
      ScanRegs u a (a-8) d n (u.getMem (W (a-8))) ∧ (∀ q, u.getMem q = s.getMem q) := by
  have e := negEight lo
  have valid : accessValid (W (a-8)) 8 = true := by
    apply accessValid_of_nat
    · rw [W,bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hi;omega)]
      omega
    · rw [W,bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hi;omega)]
      omega
  have st := symRun_sound setCopyBlock hc.copy s hp (by
    simp only [setCopyBlock.res,Result.obligs,Oblig.all,Oblig.holds,Addr.eval,E.eval,ha,e,valid])
  refine ⟨_,st,rfl,rfl,rfl,rfl,⟨ha,?_,hd,hn,?_⟩,fun _ => rfl⟩
  · change s.getReg .x8 + 0xfffffffffffffff8#64 = _
    rw [ha,e]
  · change s.getMem (s.getReg .x8 + 0xfffffffffffffff8#64) = s.getMem (W (a-8))
    rw [ha,e]

theorem transfer (hc : Engine im) {s : MachineState} {a d n : Nat}
    (hp : s.pc = 0x1eb4) (ha : s.getReg .x8 = W a) (hd : s.getReg .x9 = W d)
    (hn : s.getReg .x10 = W n) (pos : 0 < n) (lo : 8 ≤ a)
    (aa : a%8=0) (ad : d%8=0)
    (na : a+8*n ≤ MEMORY_BYTES) (nd : d+8*n ≤ MEMORY_BYTES)
    (sep : a+8*n ≤ d ∨ d+8*n+8 ≤ a) :
    ∃ t, Steps im s (5+10*n+1+2) (5+10*n+1+2) t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ t.getReg .x11 = s.getReg .x11 ∧
      t.getReg .x9 = W (d+8*n) ∧ t.getReg .x8 = W (a+8*n) ∧
      (∀ i < n, t.getMem (W (d+8*i)) = s.getMem (W (a+8*i))) ∧
      MemEqOutside [(d,d+8*n)] s t := by
  obtain ⟨u,su,up,u3,u1,u11,ur,um⟩ := copy_start hc hp ha hd hn aa lo (by omega)
  obtain ⟨v,uv,vp,vr,vd,va,vw,vm⟩ := copy_run hc.scan up ur pos lo aa ad na nd sep
  have ret := symRun_sound exitScanBlock hc.exit v vp trivial
  have x3 := (vr .x3 (by decide)).trans u3
  have p : (exitScanBlock.res.toState v).pc = 0x1ec8 := by
    change v.getReg .x3 &&& ~~~1#64 = _
    rw [x3]
    rfl
  have done := symRun_sound copyExitBlock hc.done _ p trivial
  refine ⟨_,((su.trans uv).trans ret).trans done,?_,?_,vd,va,?_,?_⟩
  · change v.getReg .x1 &&& ~~~1#64 = _
    rw [vr .x1 (by decide),u1]
  · exact (vr .x11 (by decide)).trans u11
  · exact fun i hi => (vw i hi).trans (um _)
  · exact fun q hq => (vm q hq).trans (um q)

theorem next_scratch (k : Nat) : W (scratch k) + 4096#64 = W (scratch (k+1)) := by
  unfold W
  rw [bv_ofNat_add (scratch k) 4096,
    show scratch k + 4096 = scratch (k+1) by unfold scratch; omega]

theorem row_start (hc : Engine im) {s : MachineState} {w p k : Nat}
    (hp : s.pc = 0x1e94) (ha : s.getReg .x11 = W (scratch k))
    (hb : s.getReg .x12 = W (scratch k - 8*widthAt w p k)) :
    ∃ u, Steps im s 7 7 u ∧ u.pc = 0x2414 ∧ u.getReg .x3 = 0x1eb0 ∧
      u.getReg .x1 = s.getReg .x1 ∧ u.getReg .x9 = s.getReg .x9 ∧
      u.getReg .x10 = s.getReg .x10 ∧ u.getReg .x11 = W (scratch (k+1)) ∧
      ScanRegs u (scratch k) (scratch k - 8*widthAt w p k) (scratch (k+1)) 444 0 ∧
      (∀ q, u.getMem q = s.getMem q) := by
  have st := symRun_sound setRowBlock hc.row s hp trivial
  have e : s.getReg .x11 + 4096#64 = W (scratch (k+1)) := by rw [ha,next_scratch]
  exact ⟨_,st,rfl,rfl,rfl,rfl,rfl,e,⟨ha,hb,e,rfl,rfl⟩,fun _ => rfl⟩

/-- Evaluate all 444 coefficients. The compact destination takes the
exact prefix requested by the existing symmetric table layout. -/
theorem evaluate (hc : Engine im) {s : MachineState} {w p k : Nat}
    (hp : s.pc = 0x1e94) (ha : s.getReg .x11 = W (scratch k))
    (hb : s.getReg .x12 = W (scratch k - 8*widthAt w p k))
    (h : CellRow s w p k) (pad : Pad s) (hw : 1 < w) (lim : w ≤ 54) (hk : k < 11) :
    ∃ t, Steps im s 4448 4448 t ∧ t.pc = 0x1eb0 ∧ t.getReg .x1 = s.getReg .x1 ∧
      t.getReg .x9 = s.getReg .x9 ∧ t.getReg .x10 = s.getReg .x10 ∧
      t.getReg .x11 = W (scratch (k+1)) ∧
      CellRow t w p (k+1) ∧ MemEqOutside [(scratch (k+1),scratch (k+1)+3552)] s t := by
  obtain ⟨u,su,up,u3,u1,u9,u10,u11,ur,um⟩ := row_start hc hp ha hb
  have hu : CellRow u w p k := fun i hi => (um _).trans (h i hi)
  have pu : Pad u := fun k hk j h1 h2 => (um _).trans (pad k hk j h1 h2)
  obtain ⟨v,uv,vp,vr,vw,vm⟩ := build_row hc.scan up ur hu pu hw lim hk
  have ret := symRun_sound exitScanBlock hc.exit v vp trivial
  refine ⟨_,(su.trans uv).trans ret,?_,(vr .x1 (by decide)).trans u1,
    (vr .x9 (by decide)).trans u9,(vr .x10 (by decide)).trans u10,
    (vr .x11 (by decide)).trans u11,?_,fun q hq => (vm q hq).trans (um q)⟩
  · change v.getReg .x3 &&& ~~~1#64 = _
    rw [vr .x3 (by decide),u3]
    rfl
  · exact fun i hi => vw i hi

theorem spanBounds (w p k : Nat) : 1 ≤ dpSpan w p k ∧ dpSpan w p k ≤ 444 := by
  unfold dpSpan
  split_ifs <;> omega

theorem emit (hc : Engine im) {s : MachineState} {w p k d : Nat}
    (hp : s.pc = 0x1eb0) (ha : s.getReg .x11 = W (scratch k))
    (hd : s.getReg .x9 = W d) (hn : s.getReg .x10 = W (dpSpan w p k))
    (h : CellRow s w p k) (hw : 1 < w) (hk : k ≤ 11)
    (ad : d%8=0) (dl : 0xff4a40 ≤ d) (du : d+8*dpSpan w p k ≤ 0xffcf70) :
    ∃ t, Steps im s (9+10*dpSpan w p k) (9+10*dpSpan w p k) t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ t.getReg .x11 = W (scratch k) ∧
      t.getReg .x9 = W (d+8*dpSpan w p k) ∧ DataAt (segment w p k) d t ∧
      MemEqOutside [(d,d+8*dpSpan w p k)] s t := by
  have load := symRun_sound takeRowBlock hc.take s hp trivial
  let u := takeRowBlock.res.toState s
  obtain ⟨hn1,hn2⟩ := spanBounds w p k
  obtain ⟨t,ut,tp,t11,t9,_,tw,tm⟩ := transfer hc (s:=u) (a:=scratch k) (n:=dpSpan w p k)
    (d:=d) rfl ha hd hn hn1 (by unfold scratch;omega) (by unfold scratch;omega)
    ad (by unfold scratch MEMORY_BYTES;omega) (by unfold MEMORY_BYTES;omega)
    (.inl (by unfold scratch;omega))
  have run := load.trans ut
  change Steps im s (1+(5+10*dpSpan w p k+1+2)) (1+(5+10*dpSpan w p k+1+2)) t at run
  rw [show 1+(5+10*dpSpan w p k+1+2)=9+10*dpSpan w p k by omega] at run
  refine ⟨t,run,tp,t11.trans ha,t9,?_,fun q hq => tm q hq⟩
  exact emit_segment hw (fun i hi => (tw i hi).trans (h i (by omega)))

end ShrincsGolfCandidate.S2769.Machine.DpBoot
