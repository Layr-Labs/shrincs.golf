import ShrincsGolfCandidate.Match.Machine.SparseCommit
import ShrincsGolfCandidate.Match.Machine.Slot

set_option Elab.async false

/-! # Retry-cache guest routines as cold guest code (PR 898 port, unit HT-3, part A)

898's `SparseTree.lean` (sections `Retry.*`) proves `SG_fail`, `SG_screen`, the shared return, `SG_advance`/`SG_sibling`
and `SG_lookup` with `Steps signImage`. Ours runs them in the VM: every straight-line block is a `ColdSteps`
(`symRun_cold_sound`: `obligsSafe`, cold range by `decide`). This file holds the blocks that need no HTA statement
(no `Commit`/`Probe`/`Reopen`/`TR`/`Hit`). Statements are 898's with `Steps signImage` -> `ColdSteps`; step and
cycle counts are 898's. -/

namespace ShrincsGolfCandidate.S2769.Machine.Retry

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe

theorem rsh8 : (8#64 : Word).toNat % 64 = 8 := rfl

theorem tree_lt (p : HTPos) (l : Nat) : htTree l p.nat < 2 ^ 64 :=
  lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans (posNat_lt p) (by decide))

end ShrincsGolfCandidate.S2769.Machine.Retry

/-! ### Recording failed prefixes while retaining successful sparse selections -/

namespace ShrincsGolfCandidate.S2769.Machine.Retry.Failure
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open HtS FtsOwn
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

abbrev W := BitVec.ofNat 64
abbrev pc (j : Nat) := W (0x4e38+4*j)
def failJump := [0x22d0106f#32]
def failCode : List (BitVec 32) := [
  0x007402b7#32, 0x4002b503#32, 0x00001337#32, 0x0e033583#32, 0x00200393#32, 0x02757e63#32,
  0x00050863#32, 0x0095d593#32, 0x10028613#32, 0x00c0006f#32, 0x20028613#32, 0x00828293#32,
  0x0182b303#32, 0x00331393#32, 0x00760633#32, 0x00b63023#32, 0x00130313#32, 0x0062bc23#32,
  0x00000513#32, 0xf6cfe06f#32, 0x00750863#32, 0x01c5d593#32, 0x00060637#32, 0x00c0006f#32,
  0x0135d593#32, 0x00061637#32, 0x0065d293#32, 0x00329293#32, 0x00c282b3#32, 0x0002b303#32,
  0x00100393#32, 0x00b393b3#32, 0x00736333#32, 0x0062b023#32, 0xfc1ff06f#32]

structure ImageAt : Prop where
  jump : CodeAt signImage (hsP 122) failJump
  code : CodeAt signImage (pc 0) failCode

theorem installed : ImageAt := ⟨CodeAt.sub codeAt_SG_ht_sign 122 1 (by decide),codeAt_SG_fail⟩

abbrev part (i n : Nat) := (failCode.drop i).take n
shrincs_block jump := symRun {} failJump (hsP 122) 60
shrincs_block start := symRun {} (part 0 6) (pc 0) 60
shrincs_block low := symRun {} (part 6 1) (pc 6) 60
shrincs_block l1 := symRun {} (part 7 3) (pc 7) 60
shrincs_block l0 := symRun {} (part 10 2) (pc 10) 60
shrincs_block push := symRun {} (part 12 6) (pc 12) 60
shrincs_block back := symRun {} (part 18 2) (pc 18) 60
shrincs_block high := symRun {} (part 20 1) (pc 20) 60
shrincs_block l3 := symRun {} (part 21 3) (pc 21) 60
shrincs_block l2 := symRun {} (part 24 2) (pc 24) 60
shrincs_block setBit := symRun {} (part 26 9) (pc 26) 60

variable {s t : MachineState} {p : HTPos} {l n a i : Nat} {c : PrefixCache}

def key (p : HTPos) (l : Nat) :=
  if l = 0 then p.nat else if l = 1 then htTree 0 p.nat else if l = 2 then 512*p.lf3.val+p.lf2.val else p.lf3.val

theorem keys (p : HTPos) : p.nat / 2^28 = key p 3 ∧ p.nat / 2^19 = key p 2 ∧
    key p 3 < 512 ∧ key p 2 < 2^18 := by
  have a : p.lf0.val < 512 := p.lf0.isLt
  have b : p.lf1.val < 992 := p.lf1.isLt
  have c : p.lf2.val < 512 := p.lf2.isLt
  have d : p.lf3.val < 412 := p.lf3.isLt
  change p.nat / 2^28 = p.lf3.val ∧ p.nat / 2^19 = 512*p.lf3.val+p.lf2.val ∧ p.lf3.val < 512 ∧ 512*p.lf3.val+p.lf2.val < 2^18
  unfold HTPos.nat
  omega

abbrev count (l : Nat) := if l = 0 then 0x740020 else 0x740018
abbrev arr (l : Nat) := if l = 0 then 0x740200 else 0x740100
abbrev bits (l : Nat) := if l = 2 then 0x61000 else 0x60000

def Args (s : MachineState) (p : HTPos) (l : Nat) : Prop :=
  s.getReg .x11 = W (key p l) ∧
    if l < 2 then s.pc = pc 12 ∧ s.getReg .x5 = W (count l - 24) ∧ s.getReg .x12 = W (arr l)
    else s.pc = pc 26 ∧ s.getReg .x12 = W (bits l)

section
theorem initial {gd : GoodDigest} (hl : l < 4) (hp : s.pc = hsP 122) (hd : DigestInMem s gd)
    (level : cell s 0x740400 = W l) :
    ∃ u, ColdSteps s 7 7 u ∧ u.pc = (if l < 2 then pc 6 else pc 20) ∧
      u.getReg .x10 = W l ∧ u.getReg .x11 = W gd.pos.nat ∧ u.getReg .x5 = 0x740000#64 ∧
      u.getReg .x7 = 2#64 ∧ RegsPreserved callerClob s u ∧ ∀ b, u.getMem b = s.getMem b := by
  have j := symRun_cold_sound jump installed.jump s hp trivial
  have jp : (jump.res.toState s).pc = pc 0 := rfl
  have z := symRun_cold_sound start (CodeAt.sub installed.code 0 6 (by decide)) _ jp (by cev [start.res] <;> decide)
  have pu : (start.res.toState (jump.res.toState s)).pc = if l < 2 then pc 6 else pc 20 := by
    change s.getMem 0x740400#64 = _ at level
    interval_cases l <;> cev [start.res,jump.res,level] <;> rfl
  have u10 : (start.res.toState (jump.res.toState s)).getReg .x10 = W l := level
  have u11 : (start.res.toState (jump.res.toState s)).getReg .x11 = W gd.pos.nat := hd.pos
  have u5 : (start.res.toState (jump.res.toState s)).getReg .x5 = 0x740000#64 := rfl
  have u7 : (start.res.toState (jump.res.toState s)).getReg .x7 = 2#64 := rfl
  have R : RegsPreserved callerClob s (start.res.toState (jump.res.toState s)) := by
    intro r hr; cases r <;> first | rfl | exact absurd (by decide) hr
  have M : ∀ b, (start.res.toState (jump.res.toState s)).getMem b = s.getMem b := fun _ => rfl
  have Z : ColdSteps s 7 7 (start.res.toState (jump.res.toState s)) := j.trans z
  exact ⟨_,Z,pu,u10,u11,u5,u7,R,M⟩

set_option maxHeartbeats 600000 in
theorem choose {gd : GoodDigest} (hl : l < 4) (hp : s.pc = hsP 122) (hd : DigestInMem s gd)
    (level : cell s 0x740400 = W l) :
    ∃ t k, k ≤ 11 ∧ ColdSteps s k k t ∧ Args t gd.pos l ∧
    RegsPreserved callerClob s t ∧ ∀ y, t.getMem y = s.getMem y := by
  obtain ⟨u,Z,pu,u10,u11,u5,u7,R,M⟩ := initial hl hp hd level
  have pos := posNat_lt gd.pos
  have kt := keys gd.pos
  by_cases e : l < 2
  · rw [if_pos e] at pu
    have y := symRun_cold_sound low (CodeAt.sub installed.code 6 1 (by decide)) _ pu trivial
    have py : (low.res.toState u).pc = if l = 0 then pc 10 else pc 7 := by
      interval_cases l <;> cev [low.res,u10] <;> rfl
    interval_cases l
    · have b := symRun_cold_sound l0 (CodeAt.sub installed.code 10 2 (by decide)) _ (show _ = pc 10 from py) trivial
      exact ⟨_,10,by decide,(Z.trans y).trans b,⟨u11,by rw [if_pos e]; exact ⟨rfl,by cev [l0.res,low.res,u5]; rfl,by cev [l0.res,low.res,u5]; rfl⟩⟩,by
        intro r hr; rw [← R _ hr]; cases r <;> first | rfl | exact absurd (by decide) hr,M⟩
    · have b := symRun_cold_sound l1 (CodeAt.sub installed.code 7 3 (by decide)) _ (show _ = pc 7 from py) trivial
      refine ⟨_,11,le_rfl,(Z.trans y).trans b,⟨?_,?_⟩,?_,M⟩
      · cev [l1.res,low.res,u11,W,show (9#64 : Word).toNat % 64 = 9 from rfl]
        rw [shr_nat _ (by omega)]
        simp only [key,if_pos,if_neg,if_false,show (1:Nat) ≠ 0 by decide, htTree, show htBitOffset 0 + htHeight 0 = 9 from rfl]
      · rw [if_pos e]; refine ⟨rfl,u5,?_⟩; cev [l1.res,low.res,u5]; rfl
      · intro r hr; rw [← R _ hr]; cases r <;> first | rfl | exact absurd (by decide) hr
  · rw [if_neg e] at pu
    have y := symRun_cold_sound high (CodeAt.sub installed.code 20 1 (by decide)) _ pu trivial
    have py : (high.res.toState u).pc = if l = 2 then pc 24 else pc 21 := by
      interval_cases l <;> cev [high.res,u10,u7] <;> rfl
    interval_cases l
    · have b := symRun_cold_sound l2 (CodeAt.sub installed.code 24 2 (by decide)) _ (show _ = pc 24 from py) trivial
      refine ⟨_,10,by decide,(Z.trans y).trans b,⟨?_,by rw [if_neg e]; exact ⟨rfl,rfl⟩⟩,?_,M⟩
      · cev [l2.res,high.res,u11,W,show (19#64 : Word).toNat % 64 = 19 from rfl]
        rw [shr_nat _ (by omega),kt.2.1]
      · intro r hr; rw [← R _ hr]; cases r <;> first | rfl | exact absurd (by decide) hr
    · have b := symRun_cold_sound l3 (CodeAt.sub installed.code 21 3 (by decide)) _ (show _ = pc 21 from py) trivial
      refine ⟨_,11,le_rfl,(Z.trans y).trans b,⟨?_,by rw [if_neg e]; exact ⟨rfl,rfl⟩⟩,?_,M⟩
      · cev [l3.res,high.res,u11,W,show (28#64 : Word).toNat % 64 = 28 from rfl]
        rw [shr_nat _ (by omega),kt.1]
      · intro r hr; rw [← R _ hr]; cases r <;> first | rfl | exact absurd (by decide) hr
theorem leave (hp : s.pc = pc 18) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = hsP 243 ∧ t.getReg .x10 = 0#64 ∧
      RegsPreserved callerClob s t ∧ ∀ y, t.getMem y = s.getMem y :=
  ⟨_,symRun_cold_sound back (CodeAt.sub installed.code 18 2 (by decide)) _ hp trivial,rfl,rfl,
    SymState.regsPreserved rfl _ _,fun _ => rfl⟩

theorem append {b v : Nat} (hp : s.pc = pc 12) (x5 : s.getReg .x5 = W b)
    (x11 : s.getReg .x11 = W v) (x12 : s.getReg .x12 = W a)
    (hb : b = 0x740000 ∨ b = 0x740008) (ha : a = 0x740100 ∨ a = 0x740200)
    (hn : i ≤ REJ_CAP) (num : cell s (b+24) = W i) :
    ∃ t, ColdSteps s 6 6 t ∧ t.pc = pc 18 ∧ RegsPreserved callerClob s t ∧
      cell t (b+24) = W (i+1) ∧ cell t (a+8*i) = W v ∧
      MemEqOutside [(b+24,b+32),(a+8*i,a+8*i+8)] s t := by
  unfold REJ_CAP at hn
  have ne : W (a+8*i) ≠ W (b+24) := ofNat_ne (by omega) (by omega) (by omega)
  unfold cell W at num
  have shift : BitVec.ofNat 64 i <<< 3 = W (8*i) := by rw [shl_nat,Nat.mul_comm]; rfl
  refine ⟨_,symRun_cold_sound push (CodeAt.sub installed.code 12 6 (by decide)) _ hp ?_,rfl,
    SymState.regsPreserved rfl _ _,?_,?_,fun y hy => ?_⟩
  all_goals cev [push.res,x5,x11,x12,cell,W,num,Retry.sh3,shift,Nat.add_zero]
  · exact ⟨sav8 (by omega) (by omega),sav8 (by omega) (by omega)⟩
  · rw [if_pos trivial]
  · rw [if_neg ne,if_pos trivial]
  · crngat hy
    have e : y ≠ W (b+24) := by rintro rfl; rw [W,bv_ofNat_toNat_of_lt (by omega)] at hy; omega
    have f : y ≠ W (a+8*i) := by rintro rfl; rw [W,bv_ofNat_toNat_of_lt (by omega)] at hy; omega
    rw [if_neg e,if_neg f]

theorem ban {v : Nat} (hp : s.pc = pc 26) (x11 : s.getReg .x11 = W v)
    (x12 : s.getReg .x12 = W a) (ha : a = 0x60000 ∨ a = 0x61000) (hv : v < 2^18) :
    ∃ t, ColdSteps s 9 9 t ∧ t.pc = pc 18 ∧ RegsPreserved callerClob s t ∧
      cell t (a+8*(v/64)) = (cell s (a+8*(v/64)) ||| (1#64 <<< (v%64))) ∧
      MemEqOutside [(a+8*(v/64),a+8*(v/64)+8)] s t := by
  have h : (BitVec.ofNat 64 v >>> 6) <<< 3 = BitVec.ofNat 64 (8*(v/64)) := by
    rw [shr_nat _ (by omega),shl_nat,Nat.mul_comm]; rfl
  refine ⟨_,symRun_cold_sound setBit (CodeAt.sub installed.code 26 9 (by decide)) _ hp ?_,rfl,
    SymState.regsPreserved rfl _ _,?_,Retry.memOne (by omega) fun y hy => ?_⟩
  all_goals cev [setBit.res,x11,x12,W,cell,Retry.sh3,show (6#64 : Word).toNat % 64 = 6 from rfl,
    h, bv_ofNat_toNat_of_lt (n := v) (by omega),Nat.add_zero,show 8*(v/64)+a = a+8*(v/64) by omega]
  · exact sav8 (by omega) (by omega)
  · rw [if_pos trivial]
  · rw [if_neg (hy _ le_rfl (by omega))]
end
abbrev changes : List (Nat × Nat) := [(0x60000,0x69000),(0x740018,0x740028),(0x740100,0x740300)]

theorem keep (h : PrefixAt s n c) (mem : MemEqOutside changes s t) :
    ∀ l < 3, (wins l c.wins).length ≤ n ∧
      cell t (0x740000 + 8*l) = W (wins l c.wins).length ∧ WinList t l (wins l c.wins) := by
  intro l hl
  obtain ⟨sz,cnt,ws⟩ := h.win l hl
  exact ⟨sz, (mem_nat mem (by omega) (by unfold changes; crng; omega)).trans cnt,
    Commit.keepList hl mem (by unfold changes; crng; decide) _ (sz.trans h.count) ws⟩

theorem list_frame (same : ∀ j < i, cell t (a+8*j) = cell s (a+8*j)) :
    ∀ xs : List Nat, xs.length ≤ i → BadList s a xs → BadList t a xs
  | [],_,_ => trivial
  | x::xs,le,h => by
    rw [List.length_cons] at le
    exact ⟨h.1,(same _ (by omega)).trans h.2.1, list_frame same xs (by omega) h.2.2⟩

theorem testBit {v j : Nat} (x : Word) :
    (x ||| (1#64 <<< (v%64))).getLsbD (j%64) =
       (decide (j%64 = v%64) || x.getLsbD (j%64)) := by
  rw [BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_one,Bool.or_comm]
  congr 1
  simp only [decide_eq_true (show j%64 < 64 by omega), decide_true,Bool.true_and]
  by_cases e : j%64 < v%64
  · simp [e, Nat.ne_of_lt e]
  · simp [e, Nat.sub_eq_zero_iff_le]; omega

theorem update_bit {v j : Nat} (ha : a ≤ 0x61000) (hj : j < 2^18)
    (val : cell t (a+8*(v/64)) = (cell s (a+8*(v/64)) ||| (1#64 <<< (v%64))))
    (mem : MemEqOutside [(a+8*(v/64),a+8*(v/64)+8)] s t) :
    bit t a j = (decide (j = v) || bit s a j) := by
  unfold bit
  by_cases b : j / 64 = v / 64
  · rw [b,val,testBit]; congr 1; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
  have e : cell t (a+8*(j/64)) = cell s (a+8*(j/64)) := mem_nat mem (by omega) (by crng; omega)
  simp [e,show j ≠ v by omega]

theorem pair_key (p : HTPos) {j : Nat} :
    (decide (j = key p 2)) = ((j/512,j%512) == (p.lf3.val,p.lf2.val)) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq, Prod.mk.injEq]
  have : p.lf2.val < 512 := p.lf2.isLt
  change j = 512*p.lf3.val+p.lf2.val ↔ _
  omega

theorem addBad {level : Nat} (h : Commit.Stage s n level c)
    (hl : l < 2) (sz : i = if l = 0 then c.bad0.length else c.bad1.length)
    (cnt : cell t (count l) = W (i+1)) (v : cell t (arr l + 8*i) = W (key p l))
    (m : MemEqOutside [(count l,count l+8),(arr l+8*i,arr l+8*i+8)] s t) :
    MemEqOutside changes s t ∧ PrefixAt t (n+1) (c.mark p l) := by
  have one := h.one
  have zero := h.zero
  have lim := h.bound
  unfold REJ_CAP at lim
  have bs := h.saved
  have g : MemEqOutside changes s t := by
    intro y hy
    unfold changes at hy
    crngat hy
    apply m
    unfold arr count
    split_ifs at * <;> crng <;> omega
  have b3 : ∀ j < 512, bit t 0x60000 j = c.bad3.contains j := by
    intro j hj
    rw [← bs.b3 j hj,bit,bit,show cell t (0x60000+8*(j/64)) = cell s (0x60000+8*(j/64)) from
      mem_nat m (by omega) (by unfold count arr; split_ifs <;> crng <;> omega)]
  have b2 : ∀ j < 2^18, bit t 0x61000 j = c.bad2.contains (j/512,j%512) := by
    intro j hj
    rw [← bs.b2 j hj,bit,bit,show cell t (0x61000+8*(j/64)) = cell s (0x61000+8*(j/64)) from
      mem_nat m (by omega) (by unfold count arr; split_ifs <;> crng <;> omega)]
  have hp := posNat_lt p
  interval_cases l
  · rw [if_pos rfl] at sz
    subst i
    simp only [PrefixCache.mark]
    rw [show key p 0 = p.nat by simp [key]] at v
    change MemEqOutside [(0x740020,0x740028),(0x740200+8*c.bad0.length,0x740200+8*c.bad0.length+8)] s t at m
    refine ⟨g,bs.count,b3,b2,⟨bs.b1.1,?_,?_⟩,⟨Nat.succ_le_succ zero,cnt,
      ⟨by omega,v,?_⟩⟩,keep (c := c) bs g⟩
    · exact (mem_nat m (by decide) (by crng; omega)).trans bs.b1.2.1
    · exact list_frame (a := 0x740100) (i := c.bad1.length) (fun j hj => mem_nat m (by omega) (by crng; omega)) _ le_rfl bs.b1.2.2
    · exact list_frame (a := 0x740200) (i := c.bad0.length) (fun j hj => mem_nat m (by omega) (by crng; omega)) _ le_rfl bs.b0.2.2
  · rw [if_neg (by decide)] at sz
    subst i
    simp only [PrefixCache.mark]
    rw [show key p 1 = htTree 0 p.nat by simp [key]] at v
    change MemEqOutside [(0x740018,0x740020),(0x740100+8*c.bad1.length,0x740100+8*c.bad1.length+8)] s t at m
    refine ⟨g,bs.count,b3,b2,⟨Nat.succ_le_succ one,cnt,
      ⟨Retry.tree_lt p 0,v,?_⟩⟩,⟨bs.b0.1,?_,?_⟩,keep (c := c) bs g⟩
    · exact list_frame (a := 0x740100) (i := c.bad1.length) (fun j hj => mem_nat m (by omega) (by crng; omega)) _ le_rfl bs.b1.2.2
    · exact (mem_nat m (by decide) (by crng; omega)).trans bs.b0.2.1
    · exact list_frame (a := 0x740200) (i := c.bad0.length) (fun j hj => mem_nat m (by omega) (by crng; omega)) _ le_rfl bs.b0.2.2

abbrev loc (p : HTPos) (l : Nat) := bits l + 8*(key p l/64)

theorem addBit (h : PrefixAt s n c) (hl : 2 ≤ l) (hl' : l < 4)
    (v : cell t (loc p l) = (cell s (loc p l) ||| (1#64 <<< (key p l % 64))))
    (m : MemEqOutside [(loc p l, loc p l + 8)] s t) :
    MemEqOutside changes s t ∧ PrefixAt t n (c.mark p l) := by
  obtain ⟨_,_,a,b⟩ := keys p
  have g : MemEqOutside changes s t := by
    intro y hy
    unfold changes at hy
    crngat hy
    apply m
    interval_cases l
    · change ∀ r ∈ [(0x61000+8*(key p 2/64),0x61000+8*(key p 2/64)+8)], _; crng; omega
    · change ∀ r ∈ [(0x60000+8*(key p 3/64),0x60000+8*(key p 3/64)+8)], _; crng; omega
  have same : ∀ j, 0x740018 ≤ j → j < 0x740300 → cell t j = cell s j :=
    fun j hj hj' => mem_nat m (by omega) (by interval_cases l <;> unfold loc bits <;> norm_num <;> omega)
  have w1 := Commit.bad_keep (.inl rfl) same _ (h.b1.1.trans h.count) h.b1.2.2
  have w0 := Commit.bad_keep (.inr rfl) same _ (h.b0.1.trans h.count) h.b0.2.2
  interval_cases l
  all_goals
    refine ⟨g,h.count,fun j hj => ?_,fun j hj => ?_,
      ⟨h.b1.1,(same _ (by decide) (by decide)).trans h.b1.2.1,w1⟩,
      ⟨h.b0.1,(same _ (by decide) (by decide)).trans h.b0.2.1,w0⟩,keep (c := c) h g⟩
  · rw [bit,show cell t (0x60000+8*(j/64)) = cell s (0x60000+8*(j/64)) from
      mem_nat m (by omega) (by unfold loc bits; norm_num; omega)]
    exact h.b3 _ hj
  · rw [update_bit (a := 0x61000) (v := key p 2) (by decide) hj v m,h.b2 _ hj,pair_key]
    have be : ((j/512,j%512) == (p.lf3.val,p.lf2.val)) = decide ((j/512,j%512) = (p.lf3.val,p.lf2.val)) := by apply Bool.eq_iff_iff.mpr; rw [beq_iff_eq,decide_eq_true_eq]
    rw [be]; simp [PrefixCache.mark,List.contains_cons]
  · rw [update_bit (a := 0x60000) (j := j) (v := key p 3) (by decide) (by omega) v m,h.b3 _ hj]
    simp [PrefixCache.mark,List.contains_cons,key]
  · rw [bit,show cell t (0x61000+8*(j/64)) = cell s (0x61000+8*(j/64)) from
      mem_nat m (by omega) (by unfold loc bits; norm_num; omega)]
    exact h.b2 _ hj

section

theorem update {level : Nat} (h : Commit.Stage s n level c) (hl : l < 4)
    (args : Args s p l) :
    ∃ t k, k ≤ 9 ∧ ColdSteps s k k t ∧ t.pc = pc 18 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside changes s t ∧ PrefixAt t (n+1) (c.mark p l) := by
  obtain ⟨x11,cond⟩ := args
  by_cases e : l < 2
  · rw [if_pos e] at cond
    obtain ⟨hp,x5,x12⟩ := cond
    let i := if l = 0 then c.bad0.length else c.bad1.length
    have le : i ≤ n := by unfold i; split; exact h.zero; exact h.one
    have eq : count l - 24 + 24 = count l := Nat.sub_add_cancel (by unfold count; split <;> decide)
    have num : cell s (count l-24+24) = W i := by
      rw [eq]
      unfold i count; split; exact h.saved.b0.2.1; exact h.saved.b1.2.1
    obtain ⟨t,z,pt,r,cnt,v,m⟩ := append hp x5 x11 x12
      (by unfold count; split <;> decide) (by unfold arr; split <;> decide) (le.trans h.bound) num
    rw [eq] at cnt m
    rw [show count l - 24 + 32 = count l + 8 by omega] at m
    exact ⟨t,6,by decide,z,pt,r,addBad h e rfl cnt v m⟩
  rw [if_neg e] at cond
  have kv : key p l < 2^18 := by
    obtain ⟨_,_,a,b⟩ := keys p
    interval_cases l <;> omega
  obtain ⟨t,z,pt,r,v,m⟩ := ban cond.1 x11 cond.2 (by unfold bits; split <;> decide) kv
  exact ⟨t,9,le_rfl,z,pt,r,addBit h.saved (by omega) hl v m⟩

/-- Publish precisely the failed prefix. All previous wins survive,
including those committed earlier during this descent. -/
theorem mark_run {level : Nat} {gd : GoodDigest} (h : Commit.Stage s n level c)
    (hl : l < 4) (hp : s.pc = hsP 122) (hd : DigestInMem s gd)
    (tag : cell s 0x740400 = W l) :
    ∃ t k, k ≤ 22 ∧ ColdSteps s k k t ∧ t.pc = hsP 243 ∧ t.getReg .x10 = 0#64 ∧
      RegsPreserved callerClob s t ∧ MemEqOutside changes s t ∧
      PrefixAt t (n+1) (c.mark gd.pos l) := by
  obtain ⟨u,i,hi,z,ready,r,m⟩ := choose hl hp hd tag
  have hu := h.frame (rs := []) (t := u) (fun a _ => m a) (by simp)
  obtain ⟨v,j,hj,y,pv,r',m',saved⟩ := update hu hl ready
  obtain ⟨t,x,pt,x10,r'',m''⟩ := leave pv
  have rr := r.trans r' (c := callerClob) (fun _ x => x) (fun _ x => x)
  exact ⟨t,_,by omega,(z.trans y).trans x,pt,x10,rr.trans r'' (fun _ x => x) (fun _ x => x),
    fun a ha => (m'' a).trans ((m' a ha).trans (m a)),
    Commit.frame (rs := []) saved (fun a _ => m'' a) (by simp)⟩
end
end ShrincsGolfCandidate.S2769.Machine.Retry.Failure

/-! ### Checking previously failed lower prefixes before the descent -/

namespace ShrincsGolfCandidate.S2769.Machine.Retry.Screen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open HtS FtsOwn
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

abbrev W := BitVec.ofNat 64
def checkCode : List (BitVec 32) := [
  0x007402b7#32, 0x00001337#32, 0x0e033683#32, 0x0182b503#32, 0x10028593#32, 0x00800613#32,
  0x0096d693#32, 0xee5ff0ef#32, 0x02051063#32, 0x0e033683#32, 0x0202b503#32, 0x20028593#32,
  0xed1ff0ef#32, 0x00051663#32, 0x00300a13#32, 0xb94fe06f#32, 0x00000513#32, 0xee8fe06f#32]
abbrev pc (j : Nat) := W (0x4ec4+4*j)
abbrev ImageAt := CodeAt signImage (pc 0) checkCode
theorem installed : ImageAt := codeAt_SG_screen
abbrev part (i n : Nat) := (checkCode.drop i).take n
shrincs_block first := symRun {} (part 0 8) (pc 0) 60
shrincs_block check1 := symRun {} (part 8 1) (pc 8) 60
shrincs_block second := symRun {} (part 9 4) (pc 9) 60
shrincs_block check0 := symRun {} (part 13 1) (pc 13) 60
shrincs_block enter := symRun {} (part 14 2) (pc 14) 60
shrincs_block skip := symRun {} (part 16 2) (pc 16) 60

variable {s t : MachineState} {p : HTPos} {n : Nat} {c : PrefixCache}
abbrev cl := Reg.x20 :: callerClob

structure Next (s : MachineState) : Prop where
  a5 : s.getReg .x5 = 0x740000#64
  a6 : s.getReg .x6 = 0x1000#64
  a12 : s.getReg .x12 = 8#64

section

theorem bad1 (hp : s.pc = pc 0) (pos : cell s 0x10e0 = W p.nat) :
    ∃ t, ColdSteps s 8 8 t ∧ t.getReg .x1 = pc 8 ∧
      Probe.Input t 0x740100 8 (cell t 0x740018).toNat (W (htTree 0 p.nat)) ∧ Next t ∧
      RegsPreserved cl s t ∧ ∀ y, t.getMem y = s.getMem y := by
  refine ⟨_,symRun_cold_sound first (CodeAt.sub installed 0 8 (by decide)) _ hp (by cev [first.res] <;> decide),
    rfl,⟨rfl,?_,rfl,rfl,?_⟩,⟨rfl,rfl,rfl⟩,SymState.regsPreserved rfl _ _,fun _ => rfl⟩
  · simp only [Probe.W,BitVec.ofNat_toNat]
    rfl
  · change s.getMem 0x10e0#64 = _ at pos
    cev [first.res,pos,W,Probe.W,show (9#64 : Word).toNat % 64 = 9 from rfl]
    rw [shr_nat _ (lt_trans (posNat_lt p) (by decide)),htTree,show htBitOffset 0+htHeight 0 = 9 from rfl]

theorem bad0 (hp : s.pc = pc 9) (ready : Next s) (pos : cell s 0x10e0 = W p.nat) :
    ∃ t, ColdSteps s 4 4 t ∧ t.getReg .x1 = pc 13 ∧
      Probe.Input t 0x740200 8 (cell t 0x740020).toNat (W p.nat) ∧
      RegsPreserved cl s t ∧ ∀ y, t.getMem y = s.getMem y := by
  refine ⟨_,symRun_cold_sound second (CodeAt.sub installed 9 4 (by decide)) _ hp ?_,rfl,
    ⟨rfl,?_,?_,ready.a12,?_⟩,SymState.regsPreserved rfl _ _,fun _ => rfl⟩
  all_goals cev [second.res,ready.a5,ready.a6,cell,W,Probe.W,BitVec.ofNat_toNat]
  all_goals first | rfl | exact pos | decide

theorem branch {j : Nat} (hj : j = 8 ∨ j = 13) (hp : s.pc = pc j) {v : Bool}
    (hit : s.getReg .x10 ≠ 0#64 ↔ v = true) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = (if v then pc 16 else pc (j+1)) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ ∀ y, t.getMem y = s.getMem y := by
  rcases hj with rfl | rfl
  · refine ⟨_,symRun_cold_sound check1 (CodeAt.sub installed 8 1 (by decide)) _ hp trivial,?_,
      fun r => by cases r <;> rfl,fun _ => rfl⟩
    cev [check1.res,bne_iff_ne,hit]
  · refine ⟨_,symRun_cold_sound check0 (CodeAt.sub installed 13 1 (by decide)) _ hp trivial,?_,
      fun r => by cases r <;> rfl,fun _ => rfl⟩
    cev [check0.res,bne_iff_ne,hit]

theorem finish {v : Bool} (hp : s.pc = if v then pc 16 else pc 14) :
    ∃ t, ColdSteps s 2 2 t ∧ RegsPreserved cl s t ∧ (∀ y, t.getMem y = s.getMem y) ∧
      if v then t.pc = hsP 243 ∧ t.getReg .x10 = 0#64 else t.pc = hsP 28 ∧ t.getReg .x20 = 3#64 := by
  cases v
  · exact ⟨_,symRun_cold_sound enter (CodeAt.sub installed 14 2 (by decide)) _ hp trivial,
      SymState.regsPreserved rfl _ _,fun _ => rfl,⟨rfl,rfl⟩⟩
  · exact ⟨_,symRun_cold_sound skip (CodeAt.sub installed 16 2 (by decide)) _ hp trivial,
      SymState.regsPreserved rfl _ _,fun _ => rfl,⟨rfl,rfl⟩⟩

theorem last (hp : s.pc = pc 9) (ready : Next s) (pos : cell s 0x10e0 = W p.nat)
    (hn : n ≤ REJ_CAP) (h : PrefixAt s n c) :
    ∃ t k j, k ≤ 160 ∧ j ≤ 235 ∧ ColdSteps s k j t ∧
      RegsPreserved cl s t ∧ (∀ y, t.getMem y = s.getMem y) ∧
      if c.bad0.contains p.nat then t.pc = hsP 243 ∧ t.getReg .x10 = 0#64
      else t.pc = hsP 28 ∧ t.getReg .x20 = 3#64 := by
  obtain ⟨u,z,x1,inp,r,m⟩ := bad0 hp ready pos
  have hc := Commit.frame (rs := []) (t := u) h (fun a _ => m a) (by simp)
  obtain ⟨v,k,j,hk,hj,y,pv,r',m',test⟩ := Probe.bad_run (lt_trans (posNat_lt p) (by decide)) (.inr rfl)
    (hc.b0.1.trans hn) hc.b0.2.1 hc.b0.2.2 inp
  rw [x1,show pc 13 &&& ~~~1#64 = pc 13 from rfl] at pv
  obtain ⟨w,b,pw,rb,mb⟩ := branch (.inr rfl) pv test
  obtain ⟨t,x,pt,mt,hout⟩ := finish (v := c.bad0.contains p.nat) pw
  have rr := r.trans r' (c := cl) (fun _ x => x) (by decide)
  have rw' : RegsPreserved cl s w := fun a ha => (rb a).trans (rr a ha)
  exact ⟨t,4+k+1+2,4+j+1+2,by omega,by omega,((z.trans y).trans b).trans x,
    rw'.trans pt (fun _ x => x) (fun _ x => x),
    fun a => (mt a).trans ((mb a).trans ((m' a).trans (m a))),hout⟩

/-- A previously failed lower prefix consumes this attempt without
adding a second record. A miss starts the descent at the fixed top. -/
theorem screen_run {gd : GoodDigest} (hp : s.pc = pc 0) (hd : DigestInMem s gd)
    (hn : n ≤ REJ_CAP) (h : PrefixAt s n c) :
    ∃ t k j, k ≤ 322 ∧ j ≤ 472 ∧ ColdSteps s k j t ∧
      RegsPreserved cl s t ∧ (∀ y, t.getMem y = s.getMem y) ∧
      Commit.Stage t n 3 c ∧
      if c.failed gd.pos then t.pc = hsP 243 ∧ t.getReg .x10 = 0#64
      else t.pc = hsP 28 ∧ t.getReg .x20 = 3#64 := by
  obtain ⟨u,z,x1,inp,ready,r,m⟩ := bad1 (p := gd.pos) hp hd.pos
  have hc := Commit.frame (rs := []) (t := u) h (fun a _ => m a) (by simp)
  obtain ⟨v,k,j,hk,hj,y,pv,r',m',test⟩ := Probe.bad_run (Retry.tree_lt gd.pos 0) (.inl rfl)
    (hc.b1.1.trans hn) hc.b1.2.1 hc.b1.2.2 inp
  rw [x1,show pc 8 &&& ~~~1#64 = pc 8 from rfl] at pv
  obtain ⟨w,b,pw,rb,mb⟩ := branch (.inl rfl) pv test
  have rr := r.trans r' (c := cl) (fun _ x => x) (by decide)
  have rw' : RegsPreserved cl s w := fun a ha => (rb a).trans (rr a ha)
  have mw : ∀ a, w.getMem a = s.getMem a := fun a => (mb a).trans ((m' a).trans (m a))
  have sw : ColdSteps s (8+k+1) (8+j+1) w := (z.trans y).trans b
  have hw := Commit.frame (rs := []) (t := w) h (fun a _ => mw a) (by simp)
  unfold PrefixCache.failed
  cases e : c.bad1.contains (htTree 0 gd.pos.nat) <;> rw [e] at pw
  · have nw : Next w := ⟨(rb _).trans ((r' _ (by decide)).trans ready.a5),
      (rb _).trans ((r' _ (by decide)).trans ready.a6),(rb _).trans ((r' _ (by decide)).trans ready.a12)⟩
    obtain ⟨t,i,d,hi,hd',x,rt,mt,out⟩ := last (p := gd.pos) pw nw ((mw _).trans hd.pos) hn hw
    exact ⟨t,8+k+1+i,8+j+1+d,by omega,by omega,sw.trans x,
      rw'.trans rt (fun _ x => x) (fun _ x => x),fun a => (mt a).trans (mw a),
      (Commit.beginStage hn hw).frame (rs := []) (fun a _ => mt a) (by simp),by simpa using out⟩
  · obtain ⟨t,x,rt,mt,out⟩ := finish (v := true) pw
    exact ⟨t,8+k+1+2,8+j+1+2,by omega,by omega,sw.trans x,
      rw'.trans rt (fun _ x => x) (fun _ x => x),fun a => (mt a).trans (mw a),
      (Commit.beginStage hn hw).frame (rs := []) (fun a _ => mt a) (by simp),by simpa using out⟩
end
end ShrincsGolfCandidate.S2769.Machine.Retry.Screen

/-! ### The shared return (898 `Retry.Descend.route`) and `SG_advance` (898 `Retry.Resume.advance`) -/

namespace ShrincsGolfCandidate.S2769.Machine.Retry.Descend
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
open HtS FtsOwn
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

abbrev W := BitVec.ofNat 64

def returnCode : List (BitVec 32) := [
  0x007402b7#32, 0x4002b303#32, 0xf20300e3#32]
abbrev ReturnImage := CodeAt signImage (hsP 207) returnCode
theorem installedReturn : ReturnImage := CodeAt.sub codeAt_SG_ht_sign 207 3 (by decide)
shrincs_block selectReturn := symRun {} returnCode (hsP 207) 60

variable {s t : MachineState} {l : Nat}

theorem route (hl : l < 4) (hp : s.pc = hsP 207) (tag : cell s 0x740400 = W l) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = (if l = 0 then hsP 153 else hsP 210) ∧
      t.getReg .x5 = 0x740000#64 ∧ t.getReg .x6 = W l ∧
      RegsPreserved callerClob s t ∧ ∀ y, t.getMem y = s.getMem y := by
  refine ⟨_,symRun_cold_sound selectReturn installedReturn s hp
    (by cev [selectReturn.res] <;> decide),?_,rfl,tag,
    SymState.regsPreserved rfl _ _,fun _ => rfl⟩
  change s.getMem 0x740400#64 = _ at tag
  interval_cases l <;> cev [selectReturn.res,tag] <;> rfl

def Tagged (s : MachineState) (l : Nat) := cell s 0x740400 = W l

end ShrincsGolfCandidate.S2769.Machine.Retry.Descend

namespace ShrincsGolfCandidate.S2769.Machine.Retry.Resume
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
open HtS FtsOwn
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

variable {s t : MachineState} {l : Nat}
abbrev W := BitVec.ofNat 64
def advanceCode : List (BitVec 32) := [0x007402b7#32, 0x4002ba03#32, 0xfffa0a13#32, 0x4142b023#32, 0xafcfe06f#32]
def linkCode : List (BitVec 32) := [0x3190106f#32]
def siblingCode : List (BitVec 32) := [0x007402b7#32, 0x006a1313#32, 0x006282b3#32, 0x3182b283#32, 0x001bc313#32,
  0x00531313#32, 0x006282b3#32, 0x0002b503#32, 0x0082b583#32, 0x0102b603#32,
  0xb8cfe06f#32]

structure ImageAt : Prop where
  advance : CodeAt signImage 0x4f88#64 advanceCode
  link : CodeAt signImage (hsP 152) linkCode
  read : CodeAt signImage 0x4f9c#64 siblingCode

shrincs_block joinAt := symRun {} [0x1540006f#32] 0x4e34#64 2
shrincs_block nextAt := symRun {} advanceCode 0x4f88#64 20
shrincs_block linkAt := symRun {} linkCode (hsP 152) 2
shrincs_block rowAt := symRun {} (siblingCode.take 4) 0x4f9c#64 20
shrincs_block loadAt := symRun {} (siblingCode.drop 4 |>.take 7) 0x4fac#64 20

theorem installed : ImageAt := ⟨codeAt_SG_advance,CodeAt.sub codeAt_SG_ht_sign 152 1 (by decide),codeAt_SG_sibling⟩

theorem advance (hl : l < 3) (hp : s.pc = 0x4e34#64) (tag : Descend.Tagged s (l+1)) :
    ∃ t, ColdSteps s 6 6 t ∧ t.pc = hsP 28 ∧ t.getReg .x20 = W l ∧
      Descend.Tagged t l ∧ RegsPreserved allClob s t ∧
      MemEqOutside [(0x740400,0x740408)] s t := by
  have z := symRun_cold_sound joinAt codeAt_SG_prefix_jump s hp trivial
  have y := symRun_cold_sound nextAt installed.advance (joinAt.res.toState s) rfl
    (by cev [nextAt.res] <;> decide)
  have r : RegsPreserved [] s (joinAt.res.toState s) := SymState.regsPreserved rfl _ _
  have rt : RegsPreserved [Reg.x5,.x20] (joinAt.res.toState s)
    (nextAt.res.toState (joinAt.res.toState s)) := SymState.regsPreserved rfl _ _
  refine ⟨_,z.trans y,rfl,?_,?_,r.trans rt (by decide) (by decide),fun b hb => ?_⟩
  · change s.getMem 0x740400#64 = _ at tag
    interval_cases l <;> cev [nextAt.res,joinAt.res,tag] <;> rfl
  · change s.getMem 0x740400#64 = _ at tag
    unfold Descend.Tagged cell
    interval_cases l <;> cev [nextAt.res,joinAt.res,tag] <;> rfl
  · have ne : b ≠ 0x740400#64 := by rintro rfl; revert hb; decide
    cev [nextAt.res,joinAt.res,ne,if_false]

end ShrincsGolfCandidate.S2769.Machine.Retry.Resume

/-! ### `SG_publish` code part (898 `Retry.Publish`: inputs, limits, invoke) -/

namespace ShrincsGolfCandidate.S2769.Machine.Retry.Publish
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open HtS FtsOwn
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

abbrev W := BitVec.ofNat 64
open ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Machine
def toCommit : List (BitVec 32) := [
  0x1a10106f#32]
def initCode : List (BitVec 32) := [
  0xfff30313#32, 0x00331813#32, 0x00580833#32, 0x00083883#32, 0x000215b7#32, 0x031585b3#32,
  0x00800537#32, 0x00a585b3#32, 0x000206b7#32, 0x00b686b3#32, 0x00831393#32, 0x007686b3#32,
  0x00188893#32, 0x0c013703#32, 0x00100537#32, 0x000017b7#32, 0x02030263#32, 0x00100393#32,
  0x00731a63#32, 0x000083b7#32, 0x00110637#32, 0x30878793#32, 0x0180006f#32, 0x000183b7#32,
  0x0080006f#32, 0x00000393#32, 0x00108637#32, 0x31078793#32, 0x007585b3#32, 0xe71ff0ef#32]
abbrev pc (j : Nat) := W (0x4f0c+4*j)
abbrev part (i n : Nat) := (initCode.drop i).take n
structure ImageAt : Prop where
  jump : CodeAt signImage (hsP 210) toCommit
  body : CodeAt signImage (pc 0) initCode
  resume : CodeAt signImage (pc 30) [0xeb1ff06f#32]
theorem installed : ImageAt :=
  ⟨CodeAt.sub codeAt_SG_ht_sign 210 1 (by decide),codeAt_SG_publish,codeAt_SG_resume⟩
shrincs_block resume := symRun {} [0xeb1ff06f#32] (pc 30) 2
shrincs_block jump := symRun {} toCommit (hsP 210) 60
shrincs_block init := symRun {} (part 0 16) (pc 0) 60
shrincs_block start := symRun {} (part 16 1) (pc 16) 60
shrincs_block one := symRun {} (part 17 2) (pc 17) 60
shrincs_block odd := symRun {} (part 19 4) (pc 19) 60
shrincs_block two := symRun {} (part 23 2) (pc 23) 60
shrincs_block zero := symRun {} (part 25 1) (pc 25) 60
shrincs_block even := symRun {} (part 26 2) (pc 26) 60
shrincs_block call := symRun {} (part 28 2) (pc 28) 60

variable {s t : MachineState} {p : HTPos} {F n l i tree : Nat} {cache : PrefixCache}
variable {w : Selected} {xs : Active}

structure Inputs (s : MachineState) (l i tree : Nat) : Prop where
  here : s.pc = pc 16
  layer : s.getReg .x6 = W l
  src : s.getReg .x10 = W 0x100000
  dst : s.getReg .x11 = W (base i)
  record : s.getReg .x13 = W (recordAt l i)
  key : s.getReg .x14 = W tree
  buf : s.getReg .x15 = W 0x1000
  addr : s.getReg .x16 = W (Commit.counter l)
  cnt : s.getReg .x17 = W (i+1)

section
abbrev offset (l : Nat) := if l = 0 then 0 else if l = 1 then 0x8000 else 0x18000
abbrev temp := [Reg.x7,.x12,.x15]
theorem limits (hl : l < 3) (a : Inputs s l i tree) :
    ∃ t k, k ≤ 7 ∧ ColdSteps s k k t ∧ t.pc = pc 28 ∧ t.getReg .x7 = W (offset l) ∧
      t.getReg .x12 = W (Commit.heapEnd l) ∧ t.getReg .x15 = W (Commit.digitEnd l) ∧
      RegsPreserved temp s t ∧ ∀ y, t.getMem y = s.getMem y := by
  have z := symRun_cold_sound start (CodeAt.sub installed.body 16 1 (by decide)) _ a.here trivial
  have pz : (start.res.toState s).pc = if l = 0 then pc 25 else pc 17 := by
    interval_cases l <;> cev [start.res,a.layer] <;> rfl
  by_cases e : l = 0
  · subst l
    have y := symRun_cold_sound zero (CodeAt.sub installed.body 25 1 (by decide)) _ (show _ = pc 25 from pz) trivial
    have x := symRun_cold_sound even (CodeAt.sub installed.body 26 2 (by decide)) (zero.res.toState (start.res.toState s)) rfl trivial
    refine ⟨_,4,by decide,(z.trans y).trans x,rfl,rfl,rfl,?_,?_,fun _ => rfl⟩
    · cev [even.res,zero.res,start.res,a.buf]; rfl
    · intro r hr; cases r <;> first | exact absurd (by decide) hr | rfl
  rw [if_neg e] at pz
  have y := symRun_cold_sound one (CodeAt.sub installed.body 17 2 (by decide)) _ pz trivial
  have py : (one.res.toState (start.res.toState s)).pc = if l = 1 then pc 19 else pc 23 := by
    interval_cases l <;> cev [one.res,start.res,a.layer] <;> rfl
  have hpos : 1 ≤ l := by omega
  interval_cases l
  · have x := symRun_cold_sound odd (CodeAt.sub installed.body 19 4 (by decide)) _ (show _ = pc 19 from py) trivial
    refine ⟨_,7,le_rfl,(z.trans y).trans x,rfl,rfl,rfl,?_,?_,fun _ => rfl⟩
    · cev [odd.res,one.res,start.res,a.buf]; rfl
    · intro r hr; cases r <;> first | exact absurd (by decide) hr | rfl
  · have x := symRun_cold_sound two (CodeAt.sub installed.body 23 2 (by decide)) _ (show _ = pc 23 from py) trivial
    have w := symRun_cold_sound even (CodeAt.sub installed.body 26 2 (by decide))
      (two.res.toState (one.res.toState (start.res.toState s))) rfl trivial
    refine ⟨_,7,le_rfl,((z.trans y).trans x).trans w,rfl,rfl,rfl,?_,?_,fun _ => rfl⟩
    · cev [even.res,two.res,one.res,start.res,a.buf]; rfl
    · intro r hr; cases r <;> first | exact absurd (by decide) hr | rfl

theorem invoke (hl : l < 3) (a : Inputs s l i tree) :
    ∃ t k, k ≤ 9 ∧ ColdSteps s k k t ∧ Commit.Args t l i tree ∧ t.getReg .x1 = pc 30 ∧
      RegsPreserved callerClob s t ∧ ∀ y, t.getMem y = s.getMem y := by
  obtain ⟨u,k,hk,z,pu,u7,u12,u15,r,m⟩ := limits hl a
  have y := symRun_cold_sound call (CodeAt.sub installed.body 28 2 (by decide)) _ pu trivial
  have r' : RegsPreserved callerClob u (call.res.toState u) := SymState.regsPreserved rfl _ _
  refine ⟨_,k+2,by omega,z.trans y,⟨rfl,(r _ (by decide)).trans a.src,?_,u12,
    (r _ (by decide)).trans a.record,(r _ (by decide)).trans a.key,u15,
    (r _ (by decide)).trans a.addr,(r _ (by decide)).trans a.cnt⟩,rfl,
    r.trans r' (by decide) (fun _ x => x),m⟩
  have u11 := (r .x11 (by decide)).trans a.dst
  cev [call.res,u11,u7,W]; rfl

end
end ShrincsGolfCandidate.S2769.Machine.Retry.Publish

/-! ### `SG_lookup` code part (898 `Retry.Lookup`: dispatch, tag) -/

namespace ShrincsGolfCandidate.S2769.Machine.Retry.Lookup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open HtS FtsOwn
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

open ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Machine
variable {s t : MachineState} {seed : BitVec 128} {gd : GoodDigest} {t3 : Scheme.Top}
variable {F n l : Nat} {cache : PrefixCache} {up : Node}
def toLookup : List (BitVec 32) := [0x4550106f#32]
/-- 898 `HtS.offerPC` (HtSignPath). -/
abbrev offerPC : Word := 0x3ffc#64

abbrev W := BitVec.ofNat 64
abbrev pc (j : Nat) := W (0x4fd4+4*j)
abbrev part (i n : Nat) := (CODE_SG_lookup.drop i).take n
abbrev ImageAt := CodeAt signImage (pc 0) CODE_SG_lookup
variable {i H : Nat} {p : HTPos}

shrincs_block routeAt := symRun {} (part 0 1) (pc 0) 30
shrincs_block offerAt := symRun {} (part 1 1) (pc 1) 30
shrincs_block tagAt := symRun {} (part 2 4) (pc 2) 30
shrincs_block crownAt := symRun {} (part 6 6) (pc 6) 30
shrincs_block childAt := symRun {} (part 12 12) (pc 12) 30
shrincs_block indexAt := symRun {} (part 24 5) (pc 24) 30
shrincs_block probeAt := symRun {} (part 29 10) (pc 29) 30
shrincs_block testAt := symRun {} (part 39 1) (pc 39) 30
shrincs_block freshAt := symRun {} (part 40 2) (pc 40) 30
shrincs_block locAt := symRun {} (part 42 14) (pc 42) 30
shrincs_block saveAt := symRun {} (part 56 8) (pc 56) 30
shrincs_block branchAt := symRun {} (part 64 1) (pc 64) 30
shrincs_block missAt := symRun {} (part 65 4) (pc 65) 30
shrincs_block hitAt := symRun {} (part 69 7) (pc 69) 30

section
variable (img : ImageAt)
include img

theorem dispatch (hp : s.pc = pc 0) (hl : l < 4) (x : s.getReg .x20 = W l) :
    ∃ t, ColdSteps s (if l = 0 then 2 else 1) (if l = 0 then 2 else 1) t ∧
      t.pc = (if l = 0 then offerPC else pc 2) ∧ (∀ r, t.getReg r = s.getReg r) ∧
      ∀ a, t.getMem a = s.getMem a := by
  have z := symRun_cold_sound routeAt (CodeAt.sub img 0 1 (by decide)) s hp trivial
  have r : RegsPreserved [] s (routeAt.res.toState s) := SymState.regsPreserved rfl _ _
  have pt : (routeAt.res.toState s).pc = if l = 0 then pc 1 else pc 2 := by
    interval_cases l <;> cev [routeAt.res,x] <;> decide
  split_ifs with h
  · rw [if_pos h] at pt
    have y := symRun_cold_sound offerAt (CodeAt.sub img 1 1 (by decide)) _ pt trivial
    have r' : RegsPreserved [] (routeAt.res.toState s) (offerAt.res.toState (routeAt.res.toState s)) :=
      SymState.regsPreserved rfl _ _
    exact ⟨_,z.trans y,rfl,fun a => (r' a (by simp)).trans (r a (by simp)),fun _ => rfl⟩
  · exact ⟨_,z,by rwa [if_neg h] at pt,fun a => r a (by simp),fun _ => rfl⟩

theorem tag (hp : s.pc = pc 2) (hl : l < 3) (x : s.getReg .x20 = W (l+1)) :
    ∃ t, ColdSteps s 4 4 t ∧ t.pc = (if l = 2 then pc 6 else pc 12) ∧
      t.getReg .x5 = 0x740000#64 ∧ Descend.Tagged t (l+1) ∧
      RegsPreserved callerClob s t ∧ MemEqOutside [(0x740400,0x740408)] s t := by
  refine ⟨_,symRun_cold_sound tagAt (CodeAt.sub img 2 4 (by decide)) _ hp (by cev [tagAt.res] <;> decide),?_,
    rfl,?_,SymState.regsPreserved rfl _ _,fun a ha => ?_⟩
  · interval_cases l <;> cev [tagAt.res,x] <;> decide
  · unfold Descend.Tagged cell
    cev [tagAt.res,x]; rfl
  · have ne : a ≠ 0x740400#64 := by rintro rfl; revert ha; decide
    cev [tagAt.res,ne,if_false]


end

end ShrincsGolfCandidate.S2769.Machine.Retry.Lookup
