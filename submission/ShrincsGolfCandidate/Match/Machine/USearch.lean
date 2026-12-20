-- Modified 2026-12-19 (Yukon, size trim): doc and block comments removed to keep the submission under the 32 MiB limit; no code change.
-- Modified 2026-12-19 (Yukon, signer 2B): `lowerFolds` = `front` ++ dispatch blocks (0x29d0) ++ chain loop; `LowerAt` has the walk pair at 0x4130 (from `WalkSharedAt`); Lower.linked takes the walk words.
-- Modified 2026-12-19 (Yukon, keygen+signer K1L): the selector layout has the entry jump and the walk tail; linked layers take WalkSharedAt; the top search enters through the stub.
-- Modified 2026-12-19 (Yukon, signer M1): `lowerFolds` is the bank, the loop and its return, then `holeWords` (grid, twins, finish, paths) at 0x2b5c; T3 tree cost.
-- Modified 2026-12-19 (Yukon, signer D): the linked lemmas give `Guard.Lay`.
-- Modified 2026-12-18 (Yukon, signer S): the linked layers take `hw`, the shared walk (Retry.sharedCode) in `rest`; the selector's exit slots at 0x3478 and 0x3480 jump to the dispatchers at 0x2268 and 0x227c; the top search's exits go through them (`handlers` restates the selector continuation with 4- and 6-step routes).
-- Modified 2026-12-18 (Yukon, signer B): the lazy search calls the selector's sorter at 0x3560 instead of the copy at 0x19dc (`jal x1` at 0x2648 re-encoded, `Installed.sort` and `call` at 0x3560); the linked layers take `hs`, the sorter's 72 words in `rest` (`route_sort` for the signer's route).
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Adjust address loads to the shared data layout. Update intermediate signer byte-size identities. Relocate absolute addresses for shared width-43 tables. Reassemble both halves of the relocated address. Use the shortened NTT section size. Adjust the address materialized with LUI and ADDI. Reserve 42 words for the shared digit decoder before the unrank entry.
import ShrincsGolfCandidate.Match.Machine.KeygenTopOk
import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.UFts
import ShrincsGolfCandidate.Match.Machine.SrAll


namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Twins
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.MemPreds
open Survive.Link Packed ShrincsGolfCandidate.S2769.Scheme

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

def code : List (BitVec 32) := [
  0x00040937#32,0x000609b7#32,0x0589bc23#32,0x0799bc23#32,0x00200413#32,
  0x00641493#32,0x012484b3#32,0x00541a13#32,0x013a0a33#32,0x0184ec83#32,
  0x0084ea83#32,0x000a8693#32,0x00eda537#32,0x00ef25b7#32,0x00000893#32,
  0x719000ef#32,0xce0894e3#32,0x018a3303#32,0xfff30313#32,0x00131393#32,
  0x006383b3#32,0x00339393#32,0x015383b3#32,0x0003b683#32,0x0083b703#32,
  0x0103e783#32,0x0107d813#32,0x03079793#32,0x0307d793#32,0x00da3023#32,
  0x00ea3423#32,0x000a3823#32,0x006a3c23#32,0x00080e63#32,0x00141413#32,
  0x00541393#32,0x013383b3#32,0x00f3bc23#32,0x0303bc23#32,0xf79ff06f#32,
  0x00100293#32,0x00540e63#32,0x00147313#32,0x00031663#32,0x00140413#32,
  0xf61ff06f#32,0x00145413#32,0xfe5ff06f#32,0x00100513#32]

shrincs_block binit := symRun { noAlias := true } ((code.drop 0).take 5) 0x260c#64 5
shrincs_block bvisit := symRun { noAlias := true } ((code.drop 5).take 4) 0x2620#64 4
shrincs_block bcall := symRun { noAlias := true } ((code.drop 9).take 7) 0x2630#64 7
shrincs_block btest := symRun { noAlias := true } ((code.drop 16).take 1) 0x264c#64 1
shrincs_block bindex := symRun { noAlias := true } ((code.drop 17).take 6) 0x2650#64 6
shrincs_block bvalue := symRun { noAlias := true } ((code.drop 23).take 6) 0x2668#64 6
shrincs_block bwrite := symRun { noAlias := true } ((code.drop 29).take 5) 0x2680#64 5
shrincs_block bdescend := symRun { noAlias := true } ((code.drop 34).take 3) 0x2694#64 3
shrincs_block brefs := symRun { noAlias := true } ((code.drop 37).take 3) 0x26a0#64 3
shrincs_block bdone := symRun { noAlias := true } ((code.drop 40).take 2) 0x26ac#64 2
shrincs_block bparity := symRun { noAlias := true } ((code.drop 42).take 2) 0x26b4#64 2
shrincs_block bright := symRun { noAlias := true } ((code.drop 44).take 2) 0x26bc#64 2
shrincs_block bup := symRun { noAlias := true } ((code.drop 46).take 2) 0x26c4#64 2
shrincs_block bsuccess := symRun { noAlias := true } ((code.drop 48).take 1) 0x26cc#64 1

structure Installed (im : Image) : Prop where
  enter : CodeAt im twinPC [0x2980006f#32]
  body : CodeAt im 0x260c code
  sort : CodeAt im 0x3560 CODE_sort

section
variable (resume batch : List (BitVec 32)) (main fail : BitVec 32)
    (rest : List (BitVec 32)) (extra : List Byte)

def signer := Left.marked resume batch main fail 0x2980006f (code ++ rest) extra

theorem size (space : resume.length+batch.length = 53) :
    (signer resume batch main fail rest extra).byteSize =
      132256 + 4*rest.length + extra.length := by
  rw [signer,Left.marked_size _ _ _ _ _ _ _ space,List.length_append,
    show code.length = 49 from rfl]; omega

theorem valid (space : resume.length+batch.length = 53)
    (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    (hb : 132256 + 4*rest.length + extra.length < MAX_PROGRAM_BYTES) :
    (signer resume batch main fail rest extra).Valid ⟨2754⟩ layout69 := by
  apply Left.marked_valid _ _ _ _ _ _ _ space he ha
  rw [List.length_append,show code.length = 49 from rfl]; omega

theorem linked (space : resume.length+batch.length = 53) (hb : 939+rest.length < 2^32)
    (hs : (rest.drop 932).take 72 = CODE_sort)
    (hw : ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.WalkSharedAt rest 730) :
    let im := signer resume batch main fail rest extra
    Installed im ∧ Left.Marked im ∧ Linked im ∧ Guard.Lay im ∧ CodeAt im 0x2414 Guard.pickCode ∧
    CodeAt im startPC [main] ∧ CodeAt im outPC [fail] ∧ CodeAt im 0x26d0 rest := by
  have len : (code ++ rest).length = 49+rest.length := List.length_append
  obtain ⟨h,retry,guard,pick,enter,stop,win,c⟩ :=
    Left.marked_linked resume batch main fail 0x2980006f (code ++ rest) extra space (by omega)
      (ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.WalkSharedAt.shift (fun _ => rfl) hw)
  have hl : 932 + 72 ≤ rest.length := by
    have e := congrArg List.length hs
    simp only [List.length_take, List.length_drop, show CODE_sort.length = 72 from rfl] at e
    omega
  refine ⟨⟨win,?_,?_⟩,h,retry,guard,pick,enter,stop,?_⟩
  · have a := CodeAt.sub c 0 49 (by omega)
    rw [List.drop_zero,← show code.length = 49 from rfl,List.take_left] at a
    exact a
  · have a := CodeAt.sub c (49+932) 72 (by omega)
    rw [show (code ++ rest).drop (49+932) = rest.drop 932 from rfl,hs] at a
    exact a
  · have a := CodeAt.sub c 49 rest.length (by omega)
    rw [show (code ++ rest).drop 49 = rest from rfl,List.take_length] at a
    exact a
end

abbrev W := BitVec.ofNat 64
def cell (i : Nat) := 0x60000+32*i
def Index (s : MachineState) (i j : Nat) := s.getMem (W (cell i+24)) = W (j+1)

structure At (s : MachineState) (i : Nat) : Prop where
  id : s.getReg .x8 = W i
  table : s.getReg .x18 = 0x40000
  heap : s.getReg .x19 = 0x60000

variable {im : Image} {s t u : MachineState} {i j eb n : Nat}

theorem visit (hc : Installed im) (pc : s.pc = 0x2620) (a : At s i) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = 0x2630 ∧ RegsPreserved [.x9,.x20] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x9 = W (stateAddr i) ∧
      t.getReg .x20 = W (cell i) := by
  refine ⟨_,symRun_sound bvisit (CodeAt.sub hc.body 5 4 (by decide)) s pc trivial,rfl,
    SymState.regsPreserved rfl s _,fun _ => rfl,?_,?_⟩
  all_goals
    simp only [Result.toState_getReg,bvisit.res,RegFile.get,E.eval,BinOp.eval,a.id,a.table,a.heap]
    apply BitVec.eq_of_toNat_eq
    simp [W,stateAddr,cell,Nat.shiftLeft_eq]
    omega

theorem call (hc : Installed im) (pc : s.pc = 0x2630)
    (row : s.getReg .x9 = W (stateAddr i)) (hi : i < 2048)
    (cnt : countAt s (stateAddr i) = n)
    (addr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = eb) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = 0x3560 ∧
      RegsPreserved [.x1,.x10,.x11,.x13,.x17,.x21,.x25] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x1 = 0x264c ∧ t.getReg .x21 = W eb ∧
      t.getReg .x25 = W n ∧ t.getReg .x10 = 0xeda000 ∧ t.getReg .x11 = 0xef2000 ∧
      t.getReg .x13 = W eb ∧ t.getReg .x17 = 0 := by
  have run := symRun_sound bcall (CodeAt.sub hc.body 9 7 (by decide)) s pc (by
    simp only [Result.obligs,bcall.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  refine ⟨_,run,rfl,SymState.regsPreserved rfl s _,fun _ => rfl,rfl,?_,?_,rfl,rfl,?_,rfl⟩
  all_goals
    simp only [Result.toState_getReg,bcall.res,RegFile.get,E.eval,BinOp.eval,row,W,bv_ofNat_add (stateAddr i) 8,bv_ofNat_add (stateAddr i) 24]
    first | rw [← addr,W] | rw [← cnt,countAt]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord]

theorem test (hc : Installed im) (pc : s.pc = 0x264c) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = (if s.getReg .x17 = 0 then 0x2650 else stopPC) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ ∀ p, t.getMem p = s.getMem p := by
  refine ⟨_,symRun_sound btest (CodeAt.sub hc.body 16 1 (by decide)) s pc trivial,?_,
    fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp),fun _ => rfl⟩
  simp [Result.toState_pc,btest.res,E.eval,CmpOp.eval,stopPC]

theorem index (hc : Installed im) (pc : s.pc = 0x2650) (hi : i < 2048)
    (p : s.getReg .x20 = W (cell i)) (b : s.getReg .x21 = W eb) (sel : Index s i j) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = 0x2668 ∧ RegsPreserved [.x6,.x7] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x6 = W j ∧ t.getReg .x7 = W (eb+24*j) := by
  have run := symRun_sound bindex (CodeAt.sub hc.body 17 6 (by decide)) s pc (by
    simp only [Result.obligs,bindex.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,p,W,bv_ofNat_add (cell i) 24]
    exact ok (by unfold cell; omega) (by unfold cell MEMORY_BYTES; omega))
  have read : s.getMem (s.getReg .x20+24#64) = W (j+1) := by rw [p,W,bv_ofNat_add (cell i) 24]; exact sel
  refine ⟨_,run,rfl,SymState.regsPreserved rfl s _,fun _ => rfl,?_,?_⟩
  · change s.getMem (s.getReg .x20+24#64) + 18446744073709551615#64 = _
    rw [read]; exact ofN_dec
  · simp only [Result.toState_getReg,bindex.res,RegFile.get,E.eval,BinOp.eval,read,W,ofN_dec,b]
    change (W j <<< 1 + W (j+1) + 18446744073709551615#64) <<< 3 + W eb = _
    rw [BitVec.add_assoc (W j <<< 1),ofN_dec,t24,BitVec.add_comm,bv_ofNat_add]

theorem value (hc : Installed im) (pc : s.pc = 0x2668)
    (ptr : s.getReg .x7 = W (eb+24*j)) (al : eb%8 = 0) (bound : eb+24*(j+1) ≤ MEMORY_BYTES)
    {e : PEnt} (rec' : EntAt s eb j e) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = 0x2680 ∧ RegsPreserved [.x13,.x14,.x15,.x16] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x13 = nodeLo0 e.v ∧ t.getReg .x14 = nodeLo1 e.v ∧
      t.getReg .x15 = W e.li ∧ t.getReg .x16 = W e.ri := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have run := symRun_sound bvalue (CodeAt.sub hc.body 23 6 (by decide)) s pc (by
    simp only [Result.obligs,bvalue.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr,W,
      accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  obtain ⟨⟨lo,hi,_⟩,bits,bl,br⟩ := rec'
  unfold lw at bits
  refine ⟨_,run,rfl,SymState.regsPreserved rfl s _,fun _ => rfl,?_,?_,?_,?_⟩
  all_goals
    simp only [Result.toState_getReg,bvalue.res,RegFile.get,E.eval,BinOp.eval,ptr,W,
      bv_ofNat_add (eb+24*j) 8,bv_ofNat_add (eb+24*j) 16]
  · exact lo
  · exact hi
  all_goals
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord,extractWord32,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
    omega

def Written (s : MachineState) (i j : Nat) (v : Node) :=
  NodeAt s (W (cell i)) v ∧ s.getMem (W (cell i+24)) = W j

theorem write (hc : Installed im) (pc : s.pc = 0x2680) (hi : i < 2048)
    (p : s.getReg .x20 = W (cell i)) (ix : s.getReg .x6 = W j) {v : Node}
    (l : s.getReg .x13 = nodeLo0 v) (r : s.getReg .x14 = nodeLo1 v) (z : nodeHiBit v = 0) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = (if s.getReg .x16 = 0 then 0x26ac else 0x2694) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ MemEqOutside [(cell i,cell i+32)] s t ∧ Written t i j v := by
  have run := symRun_sound bwrite (CodeAt.sub hc.body 29 5 (by decide)) s pc (by
    simp only [Result.obligs,bwrite.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,p,W,cell,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let t := bwrite.res.toState s
  have mem (q : Word) : t.getMem q =
      if q = W (cell i+24) then W j else if q = W (cell i+16) then 0
      else if q = W (cell i+8) then nodeLo1 v else if q = W (cell i) then nodeLo0 v
      else s.getMem q := by
    simp only [t,Result.toState,SymState.toState_getMem,bwrite.res,memEval,Addr.eval,E.eval,
      p,ix,l,r,W,BitVec.add_zero,bv_ofNat_add (cell i) 8,bv_ofNat_add (cell i) 16,bv_ofNat_add (cell i) 24]
    rfl
  have ne (x y : Nat) (h : x ≠ y) (hx : x ≤ 24) (hy : y ≤ 24) :
      W (cell i+x) ≠ W (cell i+y) := by
    intro eq
    rw [← BitVec.toNat_inj,W,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at eq
    unfold cell at eq
    omega
  refine ⟨t,run,?_,fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp),?_,⟨?_,?_,?_⟩,by rw [mem,if_pos rfl]⟩
  · simp [t,Result.toState_pc,bwrite.res,E.eval,CmpOp.eval]
  · intro q h
    have hh : q.toNat < cell i ∨ cell i+32 ≤ q.toNat := h _ (List.mem_cons_self ..)
    have miss (x : Nat) (hx : x ≤ 24) : q ≠ W (cell i+x) := by
      intro eq
      rw [eq,W,bv_ofNat_toNat_of_lt (by unfold cell; omega)] at hh
      omega
    rw [mem,if_neg (miss 24 (by decide)),if_neg (miss 16 (by decide)),if_neg (miss 8 (by decide)),
      if_neg (show q ≠ W (cell i) from miss 0 (by decide))]
  · have ne0 (x : Nat) (hx : x ≠ 0) (hy : x ≤ 24) : W (cell i) ≠ W (cell i+x) := ne 0 x (Ne.symm hx) (by decide) hy
    rw [mem,if_neg (ne0 24 (by decide) (by decide)),
      if_neg (ne0 16 (by decide) (by decide)),if_neg (ne0 8 (by decide) (by decide)),if_pos rfl]
  · rw [show W (cell i)+8#64 = W (cell i+8) from ad8 _ _,mem,
      if_neg (ne 8 24 (by decide) (by decide) (by decide)),if_neg (ne 8 16 (by decide) (by decide) (by decide)),if_pos rfl]
  · rw [show W (cell i)+16#64 = W (cell i+16) from ad8 _ _,mem,
      if_neg (ne 16 24 (by decide) (by decide) (by decide)),if_pos rfl,z]; rfl

variable {im : Image} {s t u : MachineState} {i j eb n : Nat}

theorem descend (hc : Installed im) (pc : s.pc = 0x2694) (a : At s i) (hi : i < 1024)
    {l r : Nat} (x : s.getReg .x15 = W (l+1)) (y : s.getReg .x16 = W (r+1)) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = 0x2620 ∧ At t (2*i) ∧ t.getReg .x2 = s.getReg .x2 ∧
      MemEqOutside [(cell (2*i)+24,cell (2*i)+32),(cell (2*i+1)+24,cell (2*i+1)+32)] s t ∧
      Index t (2*i) l ∧ Index t (2*i+1) r := by
  have pre := symRun_sound bdescend (CodeAt.sub hc.body 34 3 (by decide)) s pc trivial
  let u := bdescend.res.toState s
  have addr : u.getReg .x7 = W (cell (2*i)) := by
    change (s.getReg .x8 <<< 1) <<< 5 + s.getReg .x19 = _
    rw [a.id,a.heap]
    apply BitVec.eq_of_toNat_eq
    simp [W,cell,Nat.shiftLeft_eq]; omega
  have run := symRun_sound brefs (CodeAt.sub hc.body 37 3 (by decide)) u rfl (by
    simp only [Result.obligs,brefs.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,addr,W,cell,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let t := brefs.res.toState u
  have mem (q : Word) : t.getMem q =
      if q = W (cell (2*i+1)+24) then W (r+1)
      else if q = W (cell (2*i)+24) then W (l+1) else s.getMem q := by
    have eq : cell (2*i+1)+24 = cell (2*i)+56 := by unfold cell; omega
    simp only [t,Result.toState,SymState.toState_getMem,brefs.res,memEval,Addr.eval,E.eval,
      addr,W,bv_ofNat_add (cell (2*i)) 24,bv_ofNat_add (cell (2*i)) 56,eq]
    unfold W at x y
    rw [← x,← y]; rfl
  refine ⟨t,pre.trans run,rfl,⟨?_,a.table,a.heap⟩,rfl,?_,?_,?_⟩
  · change s.getReg .x8 <<< 1 = _
    rw [a.id]
    apply BitVec.eq_of_toNat_eq
    simp [W,Nat.shiftLeft_eq]; omega
  · intro p hp
    have miss (k : Nat) (hk : k = 2*i ∨ k = 2*i+1) : p ≠ W (cell k+24) := by
      have far : p.toNat < cell k+24 ∨ cell k+32 ≤ p.toNat :=
        hp (cell k+24,cell k+32) (by rcases hk with rfl|rfl <;> simp)
      rintro rfl
      rw [W,bv_ofNat_toNat_of_lt (by unfold cell; omega)] at far
      omega
    rw [mem,if_neg (miss _ (Or.inr rfl)),if_neg (miss _ (Or.inl rfl))]
  · rw [Index,mem,if_neg,if_pos rfl]
    intro eq; simp only [W,← BitVec.toNat_inj,BitVec.toNat_ofNat,cell] at eq
    omega
  · rw [Index,mem,if_pos rfl]

theorem back (hc : Installed im) (pc : s.pc = 0x26ac) {b : Nat} (hb : b < 2)
    (lo : 1 ≤ i) (hi : i < 1024) (a : At s (2*i+b)) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = (if b = 0 then 0x2620 else 0x26ac) ∧
      At t (if b = 0 then 2*i+1 else i) ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ p, t.getMem p = s.getMem p := by
  have p := symRun_sound bdone (CodeAt.sub hc.body 40 2 (by decide)) s pc trivial
  let u := bdone.res.toState s
  have ne : W (2*i+b) ≠ 1#64 := by
    intro eq; rw [← BitVec.toNat_inj,W,BitVec.toNat_ofNat] at eq; change _ = 1 at eq; omega
  have pu : u.pc = 0x26b4 := by
    simp [u,Result.toState_pc,bdone.res,E.eval,CmpOp.eval,a.id,ne]
  have q := symRun_sound bparity (CodeAt.sub hc.body 42 2 (by decide)) u pu trivial
  let v := bparity.res.toState u
  have low : u.getReg .x8 &&& 1#64 = W b := by
    change s.getReg .x8 &&& 1#64 = W b
    rw [a.id,show 1#64 = BitVec.ofNat 64 (2^1-1) by rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,W,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by decide),
      Nat.and_two_pow_sub_one_eq_mod,bv_ofNat_toNat_of_lt (by omega)]
    omega
  have pv : v.pc = if b = 0 then 0x26bc else 0x26c4 := by
    simp only [v,Result.toState_pc,bparity.res,E.eval,CmpOp.eval,BinOp.eval,low]
    interval_cases b <;> decide
  interval_cases b
  · refine ⟨_,(p.trans q).trans (symRun_sound bright (CodeAt.sub hc.body 44 2 (by decide)) v pv trivial),
      rfl,⟨?_,a.table,a.heap⟩,rfl,fun _ => rfl⟩
    change s.getReg .x8 + 1#64 = W (2*i+1)
    rw [a.id]; exact ad8 _ _
  · refine ⟨_,(p.trans q).trans (symRun_sound bup (CodeAt.sub hc.body 46 2 (by decide)) v pv trivial),
      rfl,⟨?_,a.table,a.heap⟩,rfl,fun _ => rfl⟩
    change s.getReg .x8 >>> 1 = W i
    rw [a.id]
    apply BitVec.eq_of_toNat_eq
    simp [W,Nat.shiftRight_eq_div_pow]; omega

variable {d : WalkPlan} {s t u v : MachineState} {i j k : Nat} {tr : Tr} {st : PSt}
theorem extend_range {rs ss : List (Nat × Nat)} (h : MemEqOutside rs s t)
    (inc : ∀ x ∈ rs, ∃ y ∈ ss, y.1 ≤ x.1 ∧ x.2 ≤ y.2) : MemEqOutside ss s t := by
  intro p out
  apply h
  intro x hx
  obtain ⟨y,hy,a,b⟩ := inc x hx
  have := out y hy
  omega


def ranges (d : WalkPlan) :=
  [(0x60040,cell (2*d.width)),(0x700000,d.limit),(0xeda000,0xf0a000)]

def Slot (s t : MachineState) (i : Nat) := Eqr s t (cell i) (cell i+32)
def Slab (d : WalkPlan) (s t : MachineState) (i : Nat) :=
  Eqr s t (d.entry i) (d.entry i+24*d.capacity i)

structure Frame (d : WalkPlan) (i : Nat) (s t : MachineState) : Prop where
  sp : t.getReg .x2 = s.getReg .x2
  mem : MemEqOutside (ranges d) s t
  heap : ∀ j, j < 2048 → ¬ Sub i j → Slot s t j
  slab : ∀ j, 2 ≤ j → j < 2*d.width → ¬ Sub i j → Slab d s t j

theorem Frame.same (sp : t.getReg .x2 = s.getReg .x2) (m : ∀ p, t.getMem p = s.getMem p) :
    Frame d i s t := ⟨sp,fun p _ => m p,fun _ _ _ _ _ _ => m _,fun _ _ _ _ _ _ _ => m _⟩

theorem Frame.trans (a : Frame d i s t) (b : Frame d i t u) : Frame d i s u :=
  ⟨b.sp.trans a.sp,a.mem.trans b.mem,
    fun j h g p l r => (b.heap j h g p l r).trans (a.heap j h g p l r),
    fun j l h g p x y => (b.slab j l h g p x y).trans (a.slab j l h g p x y)⟩

theorem Frame.up {e : Nat} (a : Frame d (2*i+e) s t) (he : e < 2) : Frame d i s t :=
  ⟨a.sp,a.mem,fun j h g => a.heap j h fun x => g (x.upZ he),
    fun j l h g => a.slab j l h fun x => g (x.upZ he)⟩

theorem Frame.rows (a : Frame d i s t) : Eqr s t 0x40000 0x60000 := by
  intro p lo hi
  apply a.mem
  rw [bv_ofNat_toNat_of_lt (by omega)]
  simp [ranges]; omega

def Other (d : WalkPlan) (i : Nat) (s t : MachineState) :=
  ∀ j, 2 ≤ j → j < 2*d.width → i ≠ j → Slab d s t j

theorem Frame.addRefs (a : Frame d i s t) (other : Other d i s t) (h : d.Valid) (il : 1 ≤ i) (ih : i < d.width)
    (sp : u.getReg .x2 = t.getReg .x2)
    (m : MemEqOutside [(cell (2*i)+24,cell (2*i)+32),(cell (2*i+1)+24,cell (2*i+1)+32)] t u) :
    Frame d i s u ∧ Other d i s u := by
  have bounds := d.bounds
  refine ⟨a.trans ?_,?_⟩

  refine ⟨sp,extend_range m ?_,?_,?_⟩
  · intro r hr
    refine ⟨(0x60040,cell (2*d.width)),by simp [ranges],?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl <;> unfold cell <;> dsimp <;> omega
  · intro j hj g p l r
    have nl : j ≠ 2*i := fun eq => g (eq.symm ▸ (Sub.reflZ (2*i)).upZ (e := 0) (by decide))
    have nr : j ≠ 2*i+1 := fun eq => g (eq.symm ▸ (Sub.reflZ (2*i+1)).upZ (e := 1) (by decide))
    apply m
    unfold cell at *
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp; omega
  all_goals
    intro j jl jh g p l r
    try refine Eq.trans ?_ (other j jl jh g p l r)
    have ml := (h.1 j jl jh).2.1
    have mh := WalkPlan.entry_room h jl jh
    have z := (WalkPlan.bucket_room h (i := 1) le_rfl (by omega)).2
    apply m
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [cell]; omega

theorem Frame.of_row (h : d.Valid) (il : 2 ≤ i) (ih : i < 2*d.width)
    (sp : t.getReg .x2 = s.getReg .x2)
    (m : MemEqOutside [(cell i,cell i+32),(d.entry i,d.entry i+24*d.capacity i),
      (0xeda000,0xf0a000)] s t) : Frame d i s t ∧ Other d i s t := by
  have bounds := d.bounds
  have low := (h.1 i il ih).2.1
  have high := WalkPlan.entry_room h il ih
  have z := (WalkPlan.bucket_room h (i := 1) le_rfl (by omega)).2
  refine ⟨⟨sp,extend_range m ?_,?_,?_⟩,?_⟩
  · simp only [ranges,List.forall_mem_cons,List.exists_mem_cons_iff,List.not_mem_nil,false_implies,
      implies_true,and_true,false_and,exists_false,or_false,cell]
    omega
  · intro j hj g p l r
    have ne : i ≠ j := by first | exact g | rintro rfl; exact g (Sub.reflZ _)
    apply m
    unfold cell at *
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp; omega
  all_goals
    intro j jl jh g p l r
    have a := (h.1 j jl jh).2.1
    have b := WalkPlan.entry_room h jl jh
    have ne : i ≠ j := by first | exact g | rintro rfl; exact g (Sub.reflZ _)
    apply m
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [cell]
    rcases lt_or_gt_of_ne ne with x|x
    · have := WalkPlan.slab_before h il x jh; omega
    · have := WalkPlan.slab_before h jl x ih; omega

structure Ready (d : WalkPlan) (orig s : MachineState) (i j : Nat) : Prop extends At s i where
  pc : s.pc = 0x2620
  idx : Index s i j
  rows : Eqr orig s 0x40000 0x60000
  slab : ∀ k, 2 ≤ k → k < 2*d.width → Sub i k → Slab d orig s k

theorem Slot.index (a : Slot s t i) (h : Index s i j) : Index t i j :=
  (a _ (by omega) (by omega)).trans h

theorem Written.move {x : Node} (w : Written s i j x) (a : Slot s t i) : Written t i j x := by
  obtain ⟨⟨l,r,h⟩,ix⟩ := w
  simp only [Written,NodeAt,W,bv_ofNat_add (cell i) 8,bv_ofNat_add (cell i) 16] at *
  exact ⟨⟨(a _ le_rfl (by omega)).trans l,(a _ (by omega) (by omega)).trans r,
    (a _ (by omega) (by omega)).trans h⟩,(a _ (by omega) (by omega)).trans ix⟩

def Placed (s : MachineState) : VT → Nat → Prop
  | .low x n _, i => i < 2048 ∧ Written s i n x
  | .up x l r _, i => i < 2048 ∧ (∃ j, Written s i j x) ∧ Placed s l (2*i) ∧ Placed s r (2*i+1)

theorem Placed.move {x : VT} (a : Placed s x i)
    (m : ∀ j, j < 2048 → Sub i j → Slot s t j) : Placed t x i := by
  induction x generalizing i with
  | low => exact ⟨a.1,a.2.move (m i a.1 (Sub.reflZ _))⟩
  | up _ _ _ _ hl hr =>
    obtain ⟨b,⟨j,w⟩,l,r⟩ := a
    exact ⟨b,⟨j,w.move (m i b (Sub.reflZ _))⟩,
      hl l fun k h g => m k h (g.upZ (e := 0) (by decide)),
      hr r fun k h g => m k h (g.upZ (e := 1) (by decide))⟩

theorem Placed.output {x : VT} (a : Placed s x i) : VTAt s 0x60000 x i := by
  have base (i : Nat) : (0x60000 : Word) + BitVec.ofNat 64 (32*i) = W (cell i) := ad8 _ _
  induction x generalizing i with
  | low =>
    rw [VTAt,base,show (0x60000 : Word) + BitVec.ofNat 64 (32*i+24) = W (cell i+24) by
      unfold cell W; rw [Nat.add_assoc]; exact ad8 _ _]
    exact a.2
  | up _ _ _ _ hl hr =>
    rw [VTAt,base]
    exact ⟨a.2.1.choose_spec.1,hl a.2.2.1,hr a.2.2.2⟩

variable {d : WalkPlan} {orig s t u : MachineState} {i j : Nat} {im : Image}

def edits (d : WalkPlan) (i : Nat) :=
  [(cell i,cell i+32),(d.entry i,d.entry i+24*d.capacity i),(0xeda000,0xf0a000)]

def RowExit (s : MachineState) (i j : Nat) (e : PEnt) :=
  Written s i j e.v ∧ At s i ∧ s.getReg .x15 = W e.li ∧ s.getReg .x16 = W e.ri ∧
  s.pc = (if e.ri = 0 then 0x26ac else 0x2694)

theorem row (hc : Installed im) (h : d.Valid) (il : 2 ≤ i) (ih : i < 2*d.width)
    (room : d.capacity i ≤ 10260) (a : Ready d orig s i j) {tip : Bool} {es : List PEnt}
    (saved : Saved orig (d.entry i) tip es) (cap : es.length ≤ d.capacity i)
    (cnt : countAt orig (stateAddr i) = es.length)
    (ptr : (extractWord32 (orig.getMem (W (stateAddr i+8))) 0).toNat = d.entry i)
    (sel : j < es.length) :
    ∃ t k, k ≤ SFit.sortCost (d.capacity i)+29 ∧ Steps im s k k t ∧ (Frame d i s t ∧ Other d i s t) ∧
      (if (es.map PEnt.v).Nodup then RowExit t i j (record tip j (es.getD j default))
        else t.pc = stopPC) := by
  classical
  have b := d.bounds
  have low := (h.1 i il ih).2.1
  have high := WalkPlan.entry_room h il ih
  have z := (WalkPlan.bucket_room h (i := 1) le_rfl (by omega)).2
  obtain ⟨v,rv,pv,gv,mv,base,slot⟩ := visit hc a.pc a.toAt
  have read (off : Nat) (le : off ≤ 24) : v.getMem (W (stateAddr i+off)) =
      orig.getMem (W (stateAddr i+off)) :=
    (mv _).trans (a.rows _ (by unfold stateAddr; omega) (by unfold stateAddr; omega))
  obtain ⟨w,rw',pw,gw,mw,ra,addr,len,ta,tc,eb,flag⟩ := call hc pv base (by omega)
    (n := es.length) (eb := d.entry i) (by unfold countAt; rw [read 24 le_rfl]; exact cnt)
    (by rw [read 8 (by decide)]; exact ptr)
  have sw : Saved w (d.entry i) tip es := saved.frame (d := d) cap fun p l r =>
    (mw _).trans ((mv _).trans (a.slab i il ih (Sub.reflZ i) p l r))
  obtain ⟨x,n,bill,rx,⟨px,gx,mx⟩,testEq,clean⟩ := sort_one hc.sort sw cap
    (geometry h il ih cap (by omega)) pw len ta tc eb flag
  rw [ra] at px
  obtain ⟨y,ry,py,gy,my⟩ := test hc px
  have initial := ((rv.trans rw').trans rx).trans ry
  have spend : MemEqOutside (edits d i) s y := by
    have wr : MemEqOutside (edits d i) w x := extend_range mx (by
      simp only [edits,List.forall_mem_cons,List.exists_mem_cons_iff,List.not_mem_nil,false_implies,
        implies_true,and_true,false_and,exists_false,or_false]; omega)
    exact fun p hp => (my p).trans ((wr p hp).trans ((mw p).trans (mv p)))
  have sp := (gy .x2).trans ((gx _ (by decide)).trans ((gw _ (by decide)).trans (gv _ (by decide))))
  rw [if_congr testEq rfl rfl] at py
  split
  next uniq =>
    rw [if_pos uniq] at py
    have sx := clean (testEq.mpr uniq)
    have ent : EntAt x (d.entry i) j (record tip j (es.getD j default)) := by
      have e := sx.1 j (by simpa using sel)
      simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem sel] using e
    have p20 := (gy .x20).trans ((gx _ (by decide)).trans ((gw _ (by decide)).trans slot))
    have p21 := (gy .x21).trans ((gx _ (by decide)).trans addr)
    have idx : Index y i j := by
      unfold Index
      rw [my,mx,mw,mv]
      · exact a.idx
      · rw [W,bv_ofNat_toNat_of_lt (by unfold cell; omega)]
        simp [cell]; omega
    obtain ⟨z1,r1,p1,g1,m1,x6,x7⟩ := index hc py (by omega) p20 p21 idx
    have ent' := ent.congr (n := es.length) (t := z1) (fun _ _ _ => (m1 _).trans (my _)) sel
    obtain ⟨z2,r2,p2,g2,m2,l,r,li,ri⟩ := value hc p1 x7 (h.1 i il ih).1
      (by unfold MEMORY_BYTES; omega) ent'
    obtain ⟨t,r3,p3,g3,m3,done⟩ := write hc p2 (by omega)
      ((g2 _ (by decide)).trans ((g1 _ (by decide)).trans p20)) ((g2 _ (by decide)).trans x6) l r ent.1.2.2
    have keep (q : Reg) (hq : q = .x2 ∨ q = .x8 ∨ q = .x18 ∨ q = .x19) :
        t.getReg q = s.getReg q := by
      rcases hq with rfl|rfl|rfl|rfl <;>
        exact (g3 _).trans ((g2 _ (by decide)).trans ((g1 _ (by decide)).trans ((gy _).trans
          ((gx _ (by decide)).trans ((gw _ (by decide)).trans (gv _ (by decide)))))))
    refine ⟨t,_,?_,((initial.trans r1).trans r2).trans r3,
      Frame.of_row h il ih (keep _ (.inl rfl)) ?_,done,⟨(keep _ (by simp)).trans a.id,
        (keep _ (by simp)).trans a.table,(keep _ (by simp)).trans a.heap⟩,
      (g3 _).trans li,(g3 _).trans ri,?_⟩
    · omega
    · exact fun p hp => (m3 p (fun r hr => hp r (by simp at hr; simp [hr]))).trans
        ((m2 p).trans ((m1 p).trans (spend p hp)))
    · rw [ri] at p3
      have lt := ent.2.2.2
      have iff0 : W (record tip j (es.getD j default)).ri = 0 ↔
          (record tip j (es.getD j default)).ri = 0 := by
        rw [← BitVec.toNat_inj,W,BitVec.toNat_ofNat,show (0 : Word).toNat = 0 from rfl]; omega
      simpa only [iff0] using p3
  next dup =>
    rw [if_neg dup] at py
    exact ⟨y,_,by omega,initial,Frame.of_row h il ih sp spend,py⟩

variable {d : WalkPlan} {orig s t u : MachineState} {i j : Nat} {im : Image}

def nodes : Tr → Nat
  | .tip _ => 1
  | .join _ _ l r => nodes l + nodes r + 1

def price (tr : Tr) := SFit.sortTree false tr + 48*nodes tr

theorem node_bound {layer : Fin 4} {tr : Tr} {k x : Nat} (loc : Located layer tr i k x) :
    nodes tr + 1 ≤ 2^(k+1) := by
  induction tr generalizing i k x with
  | tip =>
    rw [nodes,pow_succ]
    have := Nat.two_pow_pos k
    omega
  | join m n l r hl hr =>
    obtain ⟨pos,_,a,b⟩ := loc.join
    have l' := hl a
    have r' := hr b
    rw [Nat.sub_add_cancel pos] at l' r'
    rw [nodes,pow_succ]
    omega

def Check (im : Image) (d : WalkPlan) (orig : MachineState) (tr : Tr) (i : Nat)
    (st : PSt) (j : Nat) :=
  ∀ s, Ready d orig s i j →
    ∃ t k, k ≤ price tr ∧ Steps im s k k t ∧ Frame d i s t ∧
      (if st.twins then t.pc = stopPC else
        t.pc = 0x26ac ∧ At t i ∧ Placed t (st.pick j) i)

theorem pair (hc : Installed im) {tl tr : Tr} {l r : PSt} {x y : Nat}
    (il : 1 ≤ i) (ih : i < d.width)
    (L : Check im d orig tl (2*i) l x) (R : Check im d orig tr (2*i+1) r y)
    (pc : s.pc = 0x2620) (a : At s (2*i)) (ix : Index s (2*i) x) (iy : Index s (2*i+1) y)
    (rows : Eqr orig s 0x40000 0x60000)
    (slab : ∀ k, 2 ≤ k → k < 2*d.width → Sub i k → i ≠ k → Slab d orig s k) :
    ∃ t k, k ≤ price tl + price tr + 12 ∧ Steps im s k k t ∧ Frame d i s t ∧ Slot s t i ∧
      (if l.twins || r.twins then t.pc = stopPC else
        t.pc = 0x26ac ∧ At t i ∧ Placed t (l.pick x) (2*i) ∧ Placed t (r.pick y) (2*i+1)) := by
  have b := d.bounds
  obtain ⟨v,n,bn,rn,fn,out⟩ := L s ⟨a,pc,ix,rows,fun k kl kh g =>
    slab k kl kh (g.upZ (e := 0) (by decide)) (by have := g.geZ; omega)⟩
  have sn := fn.heap i (by omega) (by intro sub; have := sub.geZ; omega)
  cases eq : l.twins
  · rw [eq,if_neg (by decide)] at out
    obtain ⟨u,ru,pu,au,su,mu⟩ := back hc out.1 (b := 0) (by decide) il (by omega) out.2.1
    have fu := fn.trans (Frame.same su mu)
    have sy := (fu.heap (2*i+1) (by omega) (fun g => Sub.neZ il g (Sub.reflZ _))).index iy
    have ready : Ready d orig u (2*i+1) y := by
      refine ⟨au,pu,sy,fun p a b => (fu.rows p a b).trans (rows p a b),?_⟩
      intro k kl kh g p lo hi
      have := g.geZ
      exact (fu.slab k kl kh (fun h => Sub.neZ il h g) p lo hi).trans
        (slab k kl kh (g.upZ (e := 1) (by decide)) (by omega) p lo hi)
    obtain ⟨w,m,bm,rm,fm,res⟩ := R u ready
    have f := (fu.up (e := 0) (by decide)).trans (fm.up (by decide))
    have sm : Slot s w i := fun p a b =>
      (fm.heap i (by omega) (by intro sub; have := sub.geZ; omega) p a b).trans
        ((mu _).trans (sn p a b))
    have both := (rn.trans ru).trans rm
    cases er : r.twins
    · rw [er,if_neg (by decide)] at res
      obtain ⟨t,rt,pt,at',st,mt⟩ := back hc res.1 (b := 1) (by decide) il (by omega) res.2.1
      refine ⟨t,_,by omega,both.trans rt,f.trans (Frame.same st mt),
        fun p l h => (mt _).trans (sm p l h),?_⟩
      simp only [Bool.false_or,Bool.false_eq_true,if_false]
      refine ⟨pt,at',out.2.2.move ?_,res.2.2.move fun _ _ _ _ _ _ => mt _⟩
      intro k kh g p lo hi
      exact (mt _).trans ((fm.heap k kh (Sub.neZ il g) p lo hi).trans (mu _))
    · rw [er,if_pos rfl] at res
      exact ⟨w,_,by omega,both,f,sm,res⟩
  · rw [eq,if_pos rfl] at out
    simpa only [Bool.true_or,if_true] using
      (show ∃ t k, k ≤ price tl + price tr + 12 ∧ Steps im s k k t ∧ Frame d i s t ∧ Slot s t i ∧
        t.pc = stopPC from ⟨v,n,by omega,rn,fn.up (e := 0) (by decide),sn,out⟩)

theorem check (hc : Installed im) (h : d.Valid) {ends : List (List Node)}
    (hd : d.Descriptors orig ends) {tr : Tr} {st : PSt} {k x : Nat}
    (rows : Rows d orig ends tr i k x) (data : Packed.TreeAt d orig tr i st)
    (ev : Even tr st) (idx : Indexed st) (room : Room tr) (il : 2 ≤ i)
    (sel : j < st.es.length) : Check im d orig tr i st j := by
  classical
  have b := d.bounds
  induction tr generalizing i j k x st with
  | tip n =>
    cases st with
    | join => exact data.elim
    | tip es =>
      intro s a
      obtain ⟨_,ih,cap,_⟩ := rows
      obtain ⟨t,q,bill,run,⟨frame,_⟩,res⟩ := row hc h il ih (cap.symm ▸ room.cap) a data.2
        (cap.symm ▸ ev) data.1 (hd.2 i il ih).2 sel
      rw [cap] at bill
      refine ⟨t,q,?_,run,frame,?_⟩
      · simp [price,SFit.sortTree,SFit.sortNode,nodes]; omega
      by_cases nd : (es.map PEnt.v).Nodup
      · rw [if_pos nd] at res
        simp only [PSt.twins,decide_eq_true nd,Bool.not_true,Bool.false_eq_true,if_false,PSt.pick]
        exact ⟨res.2.2.2.2,res.2.1,by omega,res.1⟩
      · rw [if_neg nd] at res
        simpa [PSt.twins,nd] using res
  | join m n l r hl hr =>
    cases st with
    | tip => exact data.elim
    | join es u v step qs =>
      intro s a
      obtain ⟨_,hi,cap,_,_,_,_,rl,rr⟩ := rows
      have ih : i < 2*d.width := by omega
      have limits : d.capacity i ≤ 10260 := cap.symm ▸ room.1
      obtain ⟨t,q,bill,run,⟨frame,other⟩,res⟩ := row hc h il ih limits a data.2.1
        (cap.symm ▸ ev.1) data.1 (hd.2 i il ih).2 sel
      rw [cap] at bill
      have cost : price (.join m n l r) = SFit.sortCost n + price l + price r + 48 := by
        simp [price,SFit.sortTree,SFit.sortNode,nodes]; omega
      by_cases nd : (es.map PEnt.v).Nodup
      · rw [if_pos nd] at res
        obtain ⟨wr,here,li,ri,pt⟩ := res
        let e := es.getD j default
        have ref := idx.2.1 e (getD_mem sel)
        obtain ⟨w,pre,pw,aw,sp,mem,xl,xr⟩ := descend hc (i := i) (l := e.li) (r := e.ri)
          (by simpa [record] using pt) here (by omega) li ri
        obtain ⟨fw,ow⟩ := frame.addRefs other h (by omega) hi sp mem
        have wri : Written w i j e.v := by
          apply wr.move
          intro p lo up
          apply mem
          unfold cell at *
          rw [bv_ofNat_toNat_of_lt (by omega)]
          simp; omega
        have lc := hl rl data.2.2.2.2.1 ev.2.2.2.1 idx.2.2.1 room.2.1 (by omega) ref.1
        have rc := hr rr data.2.2.2.2.2 ev.2.2.2.2 idx.2.2.2 room.2.2 (by omega) ref.2
        obtain ⟨z,k',budget,go,f,base,out⟩ := pair hc (i := i) (by omega) hi lc rc pw aw xl xr
          (fun p l r => (fw.rows p l r).trans (a.rows p l r))
          (fun j jl jh g ne p l r => (ow j jl jh ne p l r).trans (a.slab j jl jh g p l r))
        refine ⟨z,_,by omega,(run.trans pre).trans go,fw.trans f,?_⟩
        simp only [PSt.twins,decide_eq_true nd,Bool.not_true,Bool.false_or,PSt.pick]
        split at out <;> rename_i cond
        · rw [if_pos cond]; exact out
        · rw [if_neg cond]
          exact ⟨out.1,out.2.1,by omega,⟨j,wri.move base⟩,out.2.2⟩
      · refine ⟨t,q,by omega,run,frame,?_⟩
        rw [if_neg nd] at res
        simpa [PSt.twins,nd] using res

open OracleComp ShrincsGolfCandidate.S2769.Machine.Sr.Top

variable {im : Image} {s : MachineState} {J : Job}

theorem init (hc : Installed im) (pc : s.pc = twinPC) {x y : Nat}
    (xl : s.getReg .x24 = W (x+1)) (yr : s.getReg .x25 = W (y+1)) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = 0x2620 ∧ At t 2 ∧ Index t 2 x ∧ Index t 3 y ∧
      t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside [(0x60040,0x60080)] s t := by
  have j := jump hc.enter 0x298 rfl pc
  let v := s.setPC 0x260c
  have run := symRun_sound binit (CodeAt.sub hc.body 0 5 (by decide)) v rfl (by
    simp only [Result.obligs,binit.res,Oblig.all])
  refine ⟨_,j.trans run,rfl,⟨rfl,rfl,rfl⟩,?_,?_,rfl,?_⟩
  · exact xl
  · exact yr
  · intro p hp
    have le : p.toNat < 0x60040 ∨ 0x60080 ≤ p.toNat := hp _ (List.mem_cons_self ..)
    have a : p ≠ 0x60058#64 := by rintro rfl; revert le; decide
    have b : p ≠ 0x60078#64 := by rintro rfl; revert le; decide
    simp only [Result.toState,SymState.toState_getMem,binit.res,memEval,Addr.eval,E.eval]
    change (if p = 0x60078#64 then _ else if p = 0x60058#64 then _ else _) = _
    rw [if_neg b,if_neg a]; rfl

theorem success (hc : Installed im) (pc : s.pc = 0x26ac) (a : At s 1) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = 0x26d0 ∧ t.getReg .x10 = 1 ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  have p := symRun_sound bdone (CodeAt.sub hc.body 40 2 (by decide)) s pc trivial
  have pu : (bdone.res.toState s).pc = 0x26cc := by
    simp only [Result.toState_pc,bdone.res,E.eval,CmpOp.eval,a.id]; decide
  exact ⟨_,p.trans (symRun_sound bsuccess (CodeAt.sub hc.body 48 1 (by decide)) _ pu trivial),
    rfl,rfl,rfl,fun _ => rfl⟩

private theorem offers {c : Ctx} {A : Judge} {k : Nat} {l r : PSt} (q : List (Nat × Nat))
    (n j : Nat) : PathInv (fun y => ∀ p a, y = .inl (some (p,a)) → p ∈ q)
      (offP c A k l r q n j) := by
  induction q generalizing n j with
  | nil => rw [offP]; intro p a eq; contradiction
  | cons p ps ih =>
    rw [offP]
    refine PathInv.bind (path_triv _) fun ans _ => ?_
    split
    · rintro _ _ eq; cases eq; exact List.mem_cons_self ..
    · split
      · intro _ _ eq; cases eq
      · exact PathInv.mono (ih _ _) fun y mem p a e => List.mem_cons_of_mem _ (mem p a e)

def FitsAnswer (tr : Tr) (y : Job.Answer) := ∀ p a, y = some (p,a) → FitPair tr p

theorem fit_full (c : Ctx) (A : Judge) (plain : Signer.Plain c) (tr : Tr) (k : Nat) :
    PathInv (FitsAnswer tr) (fullUP c A tr k) := by
  cases tr with
  | tip => rw [fullUP]; intro _ _ eq; contradiction
  | join m n l r =>
    have go (f n' j : Nat) (h : HalfP) (wl : Wf l h.l) (wr : Wf r h.r) (empty : h.q = []) :
        PathInv (FitsAnswer (.join m n l r)) (tryP c A m l r k f n' j h) := by
      induction f generalizing n' j h with
      | zero => rw [tryP]; intro _ _ eq; contradiction
      | succ f ih =>
        rw [tryP]
        have inv := fill_wf (b := m) (next_wf c plain l (k-1) 0) (next_wf c plain r (k-1) 1)
          (l.cap+r.cap) h h ⟨wl,wr,le_rfl,le_rfl,by simp [empty]⟩
        refine PathInv.bind inv ?_
        rintro ⟨ok,b⟩ hb
        dsimp only at hb ⊢
        split
        · refine PathInv.bind (offers _ _ _) ?_
          rintro ((_ | ⟨p,a⟩) | ⟨n2,j2⟩) mem
          · intro _ _ eq; contradiction
          · have hp := hb.q p (mem p a rfl)
            intro pair ans eq
            split at eq
            · contradiction
            · cases eq; exact ⟨hb.l.pick hp.1,hb.r.pick hp.2⟩
          · exact ih n2 j2 {b with q := []} hb.l hb.r rfl
        · intro _ _ eq; contradiction
    rw [fullUP]
    exact go _ _ _ _ (wf_init l) (wf_init r) rfl


variable {im : Image} {s : MachineState} {J : Job}

def ResultAt (J : Job) (t : MachineState) (y : Job.Answer) : Prop :=
  t.getReg .x2 = W J.F ∧
  match y with
  | none => t.pc = outPC ∧ t.getReg .x10 = 0
  | some (p,ans) => t.pc = 0x26d0 ∧ t.getReg .x10 = 1 ∧ PairAt t 0x60000 (htShape J.d.layer) p ∧
      WDigs t ((decodeHWotsTarget J.U.y J.U.cr ans).getD []) (htL J.U.y)

theorem allowance (v : J.Valid) :
    price J.l + price J.r + 21 ≤ SFit.sortBelow false (htShape J.d.layer) + 100000 := by
  have n := node_bound v.loc
  have cap := Nat.pow_le_pow_right (n := 2) (by decide) (show J.k+1 ≤ 11 by have := v.loc.1; omega)
  rw [nodes] at n
  rw [v.eq,SFit.sortBelow,price,price]
  omega

theorem finish_run (hc : Installed im) (link : Linked im) (v : J.Valid)
    {y : Job.Answer} (exit : J.Exit s y) (fit : FitsAnswer (htShape J.d.layer) y) :
    ∃ t k, k ≤ SFit.sortBelow false (htShape J.d.layer) + 100000 ∧ Steps im s k k t ∧
      MemEqOutside (ranges J.d) s t ∧ ResultAt J t y := by
  obtain ⟨sp,⟨pc,fail,rfl⟩|hit⟩ := exit
  · exact ⟨s,0,Nat.zero_le _,Steps.refl _,MemEqOutside.refl _ _,sp,pc,fail⟩
  obtain ⟨pc,hd,l,r,p,ans,tl,tr,el,er,il,ir,x,y',xl,yr,⟨ds,dec,_,digits⟩,eq⟩ := hit
  obtain ⟨u,pre,pu,au,ix,iy,su,mu⟩ := init hc pc xl yr
  have bounds := J.d.bounds
  have clear : MemEqOutside (ranges J.d) s u :=
    extend_range mu fun _ hr => by
      rw [List.mem_singleton.mp hr]
      exact ⟨(0x60040,cell (2*J.d.width)),by simp [ranges],le_rfl,by dsimp [cell]; omega⟩
  obtain ⟨_,_,_,_,_,_,_,rl,rr⟩ := v.rows hd
  have rooms := children v
  have L := check hc v.plan hd rl tl el il rooms.1 (by decide) x
  have R := check hc v.plan hd rr tr er ir rooms.2 (by decide) y'
  have rows : Eqr s u 0x40000 0x60000 := Eqr.of_out mu (by decide) (by simp)
  have slab (k : Nat) (kl : 2 ≤ k) (kh : k < 2*J.d.width) : Slab J.d s u k := by
    have := (v.plan.1 k kl kh).2.1
    have := WalkPlan.entry_room v.plan kl kh
    have := (WalkPlan.bucket_room v.plan (i := 1) le_rfl (by omega)).2
    exact Eqr.of_out mu (by unfold MEMORY_BYTES; omega) (by simp; omega)
  obtain ⟨w,n,bill,run,fr,_,out⟩ := pair hc (i := 1) le_rfl (by omega) L R pu au ix iy rows
    (fun k a b _ _ => slab k a b)
  have budget := allowance v
  have frame := clear.trans fr.mem
  have sw := fr.sp.trans (su.trans sp)
  split at out <;> rename_i cond
  · rw [if_pos cond] at eq
    subst y
    obtain ⟨t,rt,pt,fail,g,m⟩ := exhausted link out
    exact ⟨t,_,by omega,(pre.trans run).trans rt,fun q h => (m q).trans (frame q h),
      (g _ (by decide)).trans sw,pt,fail⟩
  · rw [if_neg cond] at eq
    obtain ⟨t,rt,pt,ok,st,mt⟩ := success hc out.1 out.2.1
    have final : MemEqOutside (ranges J.d) s t := fun q h => (mt q).trans (frame q h)
    have fitted := fit _ _ eq
    subst y
    refine ⟨t,_,by omega,(pre.trans run).trans rt,final,st.trans sw,pt,ok,
      ⟨fitted,Placed.output (out.2.2.1.move fun _ _ _ _ _ _ => mt _),
        Placed.output (out.2.2.2.move fun _ _ _ _ _ _ => mt _)⟩,?_⟩
    rw [dec,Option.getD_some]
    intro i hi
    have le := (by decide : ∀ l < 4, htL l ≤ 22) _ v.up.y.2
    refine (final _ ?_).trans (digits i hi)
    change ∀ r ∈ ranges J.d, (0x1260#64 + W (8*i)).toNat < r.1 ∨ r.2 ≤ (0x1260#64 + W (8*i)).toNat
    simp [ranges,W,BitVec.toNat_add]
    omega

def budget (J : Job) := J.work + (SFit.sortBelow false (htShape J.d.layer) + 100000)
def writes (J : Job) := J.writes ++ ranges J.d

theorem full_run (hc : Installed im) (link : Linked im) (v : J.Valid) (lower : J.d.layer.val < 3)
    (a : J.State s J.n SKIP_K) (pc : s.pc = restPC) (here : Here s 1)
    (initial : Packed.TreeAt J.d s (htShape J.d.layer) 1 (PSt.init (htShape J.d.layer))) :
    Amt im s (fullUP J.ctx J.judge (htShape J.d.layer) J.k) (budget J) fun t y _ calls =>
      MemEqOutside (writes J) s t ∧ ResultAt J t y ∧
      calls ≤ (htShape J.d.layer).lazyHard (fun _ => 1) J.k + mTop J.d.layer := by
  have fit := fit_full J.ctx J.judge (fun _ _ _ => rfl) (htShape J.d.layer) J.k
  have run := Wk.Amt.inv (Job.full_run link v lower a pc here initial) fit
  rw [← bind_pure (fullUP ..)]
  refine Amt.bind run (Nat.le_add_right _ _) ?_
  rintro t y cost m bound ⟨⟨mem,exit,cap⟩,f⟩
  obtain ⟨u,n,bill,go,out,res⟩ := finish_run hc link v exit f
  refine (Amt.steps (k1 := n) (K := 0) go le_rfl le_rfl (Amt.pure ?_)).mono
    (by unfold budget; omega) (fun _ _ _ _ _ h => h)
  exact ⟨fun p hp => (out p fun r hr => hp r (List.mem_append_right _ hr)).trans
    (mem p fun r hr => hp r (List.mem_append_left _ hr)),res,cap⟩

theorem search_run (hc : Installed im) (link : Linked im) (v : J.Valid) (lower : J.d.layer.val < 3)
    (a : J.State s J.n SKIP_K) (pc : s.pc = restPC) (here : Here s 1)
    (zero : ∀ i, 1 ≤ i → i < 2*J.d.width →
      s.getMem (W (stateAddr i+24)) = 0 ∧ s.getMem (W (stateAddr i+32)) = 0)
    (clear : ∀ i < (J.d.clearEnd-J.d.bucket 1)/8, s.getMem (W (J.d.bucket 1+8*i)) = 0) :
    SimRun im s (fullUP J.ctx J.judge (htShape J.d.layer) J.k) (budget J) fun t y c =>
      MemEqOutside (writes J) s t ∧ ResultAt J t y ∧
      c.blocks ≤ (htShape J.d.layer).lazyHard (fun _ => 1) J.k + mTop J.d.layer ∧
      c.cycles + 1900000 ≤ SFit.lists J.d.layer + (130+104)*mTop J.d.layer + 14*13000 := by
  have run := full_run hc link v lower a pc here (WalkPlan.init_tree v.plan zero clear a.desc.1)
  refine SimRun.conseq run le_rfl ?_
  rintro t y c ⟨cost,le,_,cyc,mem,exit,blocks⟩ _
  refine ⟨mem,exit,blocks,?_⟩
  rw [v.entries,← (v.caps lower).1] at blocks
  have := v.room lower
  unfold budget at le
  unfold ORACLE_QUERY_RISCV_CYCLES at cyc
  omega


def setupCode : List (BitVec 32) := [
  0x00040937#32,0x00001b37#32,0x08700b93#32,0x00100413#32,0x04090493#32,
  0x00cb3423#32,0x9fdff06f#32]

def start (win : BitVec 32) (rest : List (BitVec 32)) :=
  win :: (clearCode ++ (setupCode ++ rest))

structure SearchAt (im : Image) : Prop extends Installed im where
  retry : Linked im
  clear : CodeAt im 0x26d4 clearCode
  setup : CodeAt im 0x26e0 setupCode

section
variable (resume batch : List (BitVec 32)) (main fail win : BitVec 32)
    (rest : List (BitVec 32)) (extra : List Byte)

def image := signer resume batch main fail (start win rest) extra

theorem image_size (space : resume.length+batch.length = 53) :
    (image resume batch main fail win rest extra).byteSize =
      132300 + 4*rest.length + extra.length := by
  rw [image,size _ _ _ _ _ _ space,show (start win rest).length = 11+rest.length by
    simp [start,clearCode,setupCode]; omega]; omega

theorem image_valid (space : resume.length+batch.length = 53)
    (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    (hb : 132300 + 4*rest.length + extra.length < MAX_PROGRAM_BYTES) :
    (image resume batch main fail win rest extra).Valid ⟨2754⟩ layout69 := by
  apply valid _ _ _ _ _ _ space he ha
  have len : (start win rest).length = 11+rest.length := by simp [start,clearCode,setupCode]; omega
  omega

theorem image_link (space : resume.length+batch.length = 53) (hb : 950+rest.length < 2^32)
    (hs : (rest.drop 921).take 72 = CODE_sort)
    (hw : ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.WalkSharedAt rest 719) :
    let im := image resume batch main fail win rest extra
    SearchAt im ∧ Left.Marked im ∧ Guard.Lay im ∧ CodeAt im 0x2414 Guard.pickCode ∧
    CodeAt im startPC [main] ∧ CodeAt im outPC [fail] ∧ CodeAt im 0x26d0 [win] ∧
    CodeAt im 0x26fc rest := by
  have len : (start win rest).length = 11+rest.length := by simp [start,clearCode,setupCode]; omega
  obtain ⟨inst,h,retry,guard,pick,enter,stop,c⟩ :=
    linked resume batch main fail (start win rest) extra space (by omega)
      (by rw [show (start win rest).drop 932 = rest.drop 921 from rfl]; exact hs)
      (ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.WalkSharedAt.shift (fun _ => rfl) hw)
  refine ⟨⟨inst,retry,CodeAt.sub c 1 3 (by omega),CodeAt.sub c 4 7 (by omega)⟩,
    h,guard,pick,enter,stop,CodeAt.sub c 0 1 (by omega),?_⟩
  have a := CodeAt.sub c 11 rest.length (by omega)
  rw [show (start win rest).drop 11 = rest from rfl,List.take_length] at a
  exact a
end

variable {im : Image} {s t : MachineState} {J : Job} {d : WalkPlan}

def count (d : WalkPlan) := (d.clearEnd-d.bucket 1)/8
def initCost (d : WalkPlan) := 3*count d+7

theorem clear_bounds (v : d.Valid) :
    0x700000 ≤ d.bucket 1 ∧ d.bucket 1%8 = 0 ∧ 0 < count d ∧
    d.bucket 1 + 8*count d = d.clearEnd ∧ d.clearEnd ≤ d.limit := by
  have b := d.bounds
  have le := WalkPlan.clear_le v
  have first := v.2 1 le_rfl (by omega)
  have last := (v.2 (d.width-1) (by omega) (by omega)).1
  have ha : d.clearEnd%8 = 0 := by unfold WalkPlan.clearEnd; omega
  have lo := (v.1 2 le_rfl (by omega)).2.1
  have mid := WalkPlan.entry_room v (i := 2) le_rfl (by omega)
  have z := (WalkPlan.bucket_end v (i := 1) le_rfl (by omega)).2
  unfold count
  omega

theorem init_cost (v : d.Valid) (lower : d.layer.val < 3) : initCost d ≤ 1769479 := by
  have := clear_bounds v
  have : d.limit = 0xb80000 := if_neg (by omega)
  unfold initCost
  omega

structure Input (J : Job) (s : MachineState) : Prop where
  rows : LinearRows J.d s
  ends : StagedEnds J.d s J.ends
  fix : OfferFix J.U s
  sp : s.getReg .x2 = W J.F
  offers : ub s 112 = W J.n
  skips : ub s 120 = W SKIP_K
  tree : s.getReg .x12 = W J.d.tree
  first : s.getReg .x6 = W (J.d.bucket 1)
  last : s.getReg .x7 = W J.d.clearEnd
  zero : ∀ i, 1 ≤ i → i < 2*J.d.width →
    s.getMem (W (stateAddr i+24)) = 0 ∧ s.getMem (W (stateAddr i+32)) = 0

shrincs_block bsetup := symRun {} setupCode 0x26e0#64 7

theorem setup_run (hc : SearchAt im) (pc : s.pc = 0x26e0) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = restPC ∧ Here t 1 ∧ t.getReg .x22 = 0x1000 ∧
      t.getReg .x23 = 135 ∧ t.getReg .x2 = s.getReg .x2 ∧ t.getMem 0x1008 = s.getReg .x12 ∧
      ∀ p : Word, p ≠ 0x1008#64 → t.getMem p = s.getMem p := by
  have run := symRun_sound bsetup hc.setup s pc (by simp only [Result.obligs,bsetup.res,Oblig.all])
  refine ⟨_,run,rfl,⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,?_⟩
  intro p h
  change (if p = 0x1008#64 then _ else _) = _
  rw [if_neg h]; rfl

theorem prepare_run (hc : SearchAt im) (v : J.Valid) (pc : s.pc = 0x26d4) (a : Input J s) :
    ∃ t, Steps im s (initCost J.d) (initCost J.d) t ∧ t.pc = restPC ∧ Here t 1 ∧
      J.State t J.n SKIP_K ∧ Packed.TreeAt J.d t (htShape J.d.layer) 1 (PSt.init (htShape J.d.layer)) ∧
      MemEqOutside (writes J) s t := by
  have b := J.d.bounds
  obtain ⟨lo,al,nz,len,le⟩ := clear_bounds v.plan
  obtain ⟨u,ru,pu,_,gu,zero,mu⟩ := clear_run hc.clear _ nz _ _ al
    (by unfold MEMORY_BYTES; omega) len s pc a.first a.last
  obtain ⟨t,rt,pt,here,packet,radix,sp,tree,mt⟩ := setup_run hc pu
  have out : MemEqOutside [(0x1000,0x1060),(0x700000,J.d.limit)] s t := by
    intro p hp
    have low : p.toNat < 0x1000 ∨ 0x1060 ≤ p.toNat := hp (0x1000,0x1060) (by simp)
    have high : p.toNat < 0x700000 ∨ J.d.limit ≤ p.toNat := hp (0x700000,J.d.limit) (by simp)
    rw [mt,mu]
    · simp; omega
    · rintro rfl; revert low; decide
  have keep (p : Nat) (l : 0x1060 ≤ p) (h : p < 0x700000) : t.getMem (W p) = s.getMem (W p) := by
    apply out
    rw [W,bv_ofNat_toNat_of_lt (by omega)]
    simp; omega
  have read (i : Nat) (hi : i < 2*J.d.width) (off : Nat) (h : off < 64) :
      t.getMem (W (stateAddr i+off)) = s.getMem (W (stateAddr i+off)) :=
    keep _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)
  have rows : RowFrame J.d s t := ⟨fun i hi off h _ => read i hi off h,
    fun p l h => keep p (by omega) (by omega)⟩
  have same (i : Nat) (hi : i ≤ 120) : ub t i = ub s i :=
    keep _ (by unfold UB; omega) (by unfold UB; omega)
  have f := a.fix
  have desc := rows.descriptors (a.rows.descriptors a.ends)
  refine ⟨t,ru.trans rt,pt,here,⟨desc,⟨(same _ (by decide)).trans f.hd,
    (same _ (by decide)).trans f.tree,(same _ (by decide)).trans f.z6,
    (same _ (by decide)).trans f.z7,(same _ (by decide)).trans f.cr,
    (same _ (by decide)).trans f.m,f.addr,?_⟩,sp.trans ((gu _ (by decide)).trans a.sp),
    (same _ (by decide)).trans a.offers,(same _ (by decide)).trans a.skips,
    tree.trans ((gu _ (by decide)).trans a.tree),here.base,packet,radix⟩,?_,?_⟩
  · apply ro_frame f.ro out
    simp [Survive.RO_FOLD_ODD]; omega
  · refine WalkPlan.init_tree v.plan ?_ ?_ desc.1
    · intro i il ih
      rw [read i ih 24 (by decide),read i ih 32 (by decide)]
      exact a.zero i il ih
    · intro i hi
      rw [mt,zero i hi]
      intro eq
      have h : J.d.bucket 1+8*i < 2^64 := by change i < count J.d at hi; omega
      rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt h] at eq
      change _ = 4104 at eq
      omega
  · exact fun p hp => out p fun r hr => hp r (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl <;> simp [writes,Job.writes])

theorem clear_search (hc : SearchAt im) (v : J.Valid) (lower : J.d.layer.val < 3)
    (pc : s.pc = 0x26d4) (a : Input J s) :
    SimRun im s (fullUP J.ctx J.judge (htShape J.d.layer) J.k) (initCost J.d + budget J)
      fun t y c => MemEqOutside (writes J) s t ∧ ResultAt J t y ∧
        c.blocks ≤ (htShape J.d.layer).lazyHard (fun _ => 1) J.k + mTop J.d.layer ∧
        c.cycles + 130521 ≤ SFit.lists J.d.layer + (130+104)*mTop J.d.layer + 14*13000 := by
  obtain ⟨u,go,pu,here,state,initial,mu⟩ := prepare_run hc v pc a
  have run := full_run hc.toInstalled hc.retry v lower state pu here initial
  refine SimRun.conseq (SimRun.steps_then go run) le_rfl ?_
  rintro t y c ⟨c',⟨cost,le,_,cyc,mem,exit,blocks⟩,_,rfl⟩ _
  refine ⟨mu.trans mem,exit,by simpa only [ExecCost.add,Nat.zero_add] using blocks,?_⟩
  rw [v.entries,← (v.caps lower).1] at blocks
  have := v.room lower
  have := init_cost v.plan lower
  unfold budget at le
  unfold ORACLE_QUERY_RISCV_CYCLES at cyc
  simp only [ExecCost.add]
  omega

end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Twins


namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv Survive Sr.UO Sr.UO.Retry

namespace Survive.Link
set_option maxRecDepth 8000

def holeWords : List (BitVec 32) :=
  [
  0x000012b7#32,0x1182b203#32,0xffc20313#32,0x00135393#32,0x00639393#32,0x00931313#32,0x00ff31b7#32,0x5b018193#32,
  0x006181b3#32,0x007181b3#32,0x00420213#32,0x00100293#32,0x000404b7#32,0x04048493#32,0x0001b683#32,0x0081b983#32,
  0x02099993#32,0x013686b3#32,0x0101b703#32,0x0181b983#32,0x02099993#32,0x01370733#32,0x0201b903#32,0x0281b983#32,
  0x02099993#32,0x01390933#32,0x0301b883#32,0x0381ba03#32,0x00000793#32,0xfff20813#32,0x00000993#32,0x00d4b023#32,
  0x00e4b423#32,0x00f4b823#32,0x0004bc23#32,0x0204b023#32,0x0304b423#32,0x0314b823#32,0x04048493#32,0x01270733#32,
  0x005787b3#32,0x01380833#32,0xfffa0a13#32,0xfc0a18e3#32,0x04018193#32,0xfff20213#32,0xf80210e3#32,0x009e0337#32,
  0x00a403b7#32,0x00033023#32,0x00830313#32,0xfe731ce3#32,0x6180306f#32,0x00040937#32,0x000609b7#32,0x0589bc23#32,
  0x0799bc23#32,0x00200413#32,0x00641493#32,0x012484b3#32,0x00541a13#32,0x013a0a33#32,0x0184ec83#32,0x0084ea83#32,
  0x0284bb03#32,0x00300293#32,0x085b6e63#32,0x000a8693#32,0x00eda537#32,0x00ef25b7#32,0x00000893#32,0x0e9000ef#32,
  0x08089063#32,0x018a3303#32,0xfff30313#32,0x00131393#32,0x006383b3#32,0x00339393#32,0x015383b3#32,0x0003b683#32,
  0x0083b703#32,0x0103e783#32,0x0107d813#32,0x03079793#32,0x0307d793#32,0x00da3023#32,0x00ea3423#32,0x000a3823#32,
  0x006a3c23#32,0x00141413#32,0x00541393#32,0x013383b3#32,0x00f3bc23#32,0x0303bc23#32,0xf71ff06f#32,0x00100293#32,
  0x00540e63#32,0x00147313#32,0x00031663#32,0x00140413#32,0xf59ff06f#32,0x00145413#32,0xfe5ff06f#32,0xbe5ff06f#32,
  0xc89ff06f#32,0x001c9513#32,0x01950533#32,0x00351513#32,0x01550533#32,0x000a8593#32,0x00a40637#32,0x00a41293#32,
  0x00560633#32,0x04a5f663#32,0x0005b283#32,0x0085b303#32,0x01863383#32,0x01858693#32,0x02060713#32,0x02a6f463#32,
  0x0006b783#32,0x00579a63#32,0x0086b783#32,0x00679663#32,0x01873783#32,0xfa7786e3#32,0x01868693#32,0x02070713#32,
  0xfddff06f#32,0x01858593#32,0x02060613#32,0xfb9ff06f#32,0x018a3303#32,0xfff30313#32,0x00131e13#32,0x006e0e33#32,
  0x003e1e13#32,0x015e0e33#32,0x010e6783#32,0x0107d813#32,0x03079793#32,0x0307d793#32,0x000a0513#32,0x00a403b7#32,
  0x00a41e93#32,0x01d383b3#32,0x00531e93#32,0x01d383b3#32,0x00010eb7#32,0x01d50eb3#32,0x000e3603#32,0x008e3683#32,
  0x0003b283#32,0x0083bf03#32,0x0103bf83#32,0x0183b383#32,0x005eb023#32,0x01eeb423#32,0x01feb823#32,0x00c53023#32,
  0x00d53423#32,0x00753823#32,0x006a3c23#32,0xee0808e3#32,0xed5ff06f#32,0x0117de93#32,0x1ffefe93#32,0x4dd2b023#32,
  0x0102be83#32,0x1ffefe93#32,0x4dd2b423#32,0x2510106f#32,0x0ff00393#32,0x01a7d313#32,0x00001e37#32,0x491e0e13#32,
  0x03c35333#32,0x02737333#32,0x10683023#32,0x0a080813#32,0x0102b303#32,0x00935313#32,0x03080f13#32,0x06080f93#32,
  0x02737e33#32,0x02735333#32,0x01c83023#32,0x00880813#32,0xffe868e3#32,0x0182b303#32,0x030f0f13#32,0xfff862e3#32,
  0x00008067#32,0x000012b7#32,0x1182b303#32,0x00531313#32,0x000039b7#32,0x0a098993#32,0x006989b3#32,0x0602b823#32,
  0x0602bc23#32,0x0802b023#32,0x0802b423#32,0x0a028413#32,0x00002a37#32,0xa20a0a13#32,0x00028b13#32,0x0001abb7#32,
  0x048bb483#32,0x000202b7#32,0x405484b3#32,0x0e8b3903#32,0x20090913#32,0x0000b6b7#32,0x7e068693#32,0x08c00aef#32,
  0x050bb483#32,0x000182b7#32,0x10028293#32,0x405484b3#32,0x0f0b3283#32,0x3c02b313#32,0x40600333#32,0x3e037313#32,
  0x02028913#32,0x00690933#32,0x0000e6b7#32,0xdb768693#32,0x05800aef#32,0x058bb483#32,0x000082b7#32,0x20028293#32,
  0x405484b3#32,0x0f8b3903#32,0x20090913#32,0x0000b6b7#32,0x7e068693#32,0x03400aef#32,0x000204b7#32,0x100b3283#32,
  0x1382b313#32,0x40600333#32,0x19c37313#32,0x06428913#32,0x00690933#32,0x0000d6b7#32,0x76368693#32,0x00c00aef#32,
  0x000022b7#32,0x0f828067#32,0x00591293#32,0x005482b3#32,0x0182b303#32,0x006a3023#32,0x008a0a13#32,0x00194293#32,
  0x00529293#32,0x005482b3#32,0x0002b503#32,0x0082b583#32,0x0102b603#32,0x000062b7#32,0x1d428293#32,0x000280e7#32,
  0x00a43023#32,0x00b43423#32,0x01040413#32,0x00195913#32,0x00100393#32,0x00194293#32,0x00529293#32,0x005482b3#32,
  0x0002b503#32,0x0082b583#32,0x0102b603#32,0x00a9b023#32,0x00b9b423#32,0x00c9b823#32,0x02098993#32,0x00195913#32,
  0xfc791ae3#32,0x000a8067#32] ++ List.replicate 17 0x00100073#32

def movedWords : List (BitVec 32) := [
  0x0204e303#32,0x08031e63#32,0x01c4e303#32,0x00141413#32,0x00640433#32,0x00641493#32,0x012484b3#32,0x0184e303#32,
  0x0004e383#32,0x20737e63#32,0x0284b383#32,0xfc039ae3#32,0x4150306f#32,0x0006b603#32,0x0086b683#32,0x00073783#32,
  0x00873803#32,0x0104b383#32,0x01039393#32,0x60038393#32,0xffc28293#32,0x01c29293#32,0x00538533#32,0x0e0b3583#32,
  0x1240006f#32,0x000022b7#32,0x80028293#32,0x00002337#32,0x93030313#32,0x00058393#32,0x0002be03#32,0x02ae0e33#32,
  0x007e0e33#32,0x020e1e93#32,0x020ede93#32,0x01d2b023#32,0x020e5393#32,0x00828293#32,0xfe62e0e3#32,0x000f8067#32,
  0x00741393#32,0x012383b3#32,0x01c4ee03#32,0x000e0863#32,0x0183ec03#32,0x00030c93#32,0x00c0006f#32,0x00030c13#32,
  0x0583ec83#32,0x0083ee83#32,0x0483ef03#32,0x001c1f93#32,0x018f8fb3#32,0x003f9f93#32,0x01fe86b3#32,0xfe868693#32,
  0x001c9f93#32,0x019f8fb3#32,0x003f9f93#32,0x01ff0733#32,0xfe870713#32,0x00068e93#32,0x000e0463#32,0x00070e93#32,
  0x014eee83#32,0x03d4a023#32,0x00100313#32,0x12640c63#32,0x0284b283#32,0x00300313#32,0xee62e2e3#32,0xf0629ce3#32,
  0x00a402b7#32,0x00b41313#32,0x006282b3#32,0x005c1313#32,0x00530333#32,0x005c9393#32,0x005383b3#32,0x0006b603#32,
  0x0086b683#32,0x00073783#32,0x00873803#32,0xff833703#32,0x3f83b883#32,0x000c8d13#32,0x00000e13#32,0x0104b383#32,
  0x0184e303#32,0x03039393#32,0x0e0b3583#32,0x007585b3#32,0x00189893#32,0x01170733#32,0x02871713#32,0x50070513#32,
  0x000d0c93#32,0x00ab3023#32,0x00bb3423#32,0x00cb3823#32,0x00db3c23#32,0x02fb3023#32,0x030b3423#32,0x020b3823#32,
  0x020b3c23#32,0x000b0513#32,0x04000593#32,0x040b0613#32,0x00000293#32,0x00000073#32,0x00063683#32,0x00863703#32,
  0x01063303#32,0x03737333#32,0x00871713#32,0x00875713#32,0x03831313#32,0x00e36733#32,0x1a10306f#32,0x00001537#32,
  0x0e853283#32,0x00c29293#32,0x00428293#32,0x00553023#32,0x0e053283#32,0x0092d293#32,0x00553423#32,0x00060337#32,
  0x04033283#32,0x00553823#32,0x04833283#32,0x00553c23#32,0x06033283#32,0x02553023#32,0x06833283#32,0x02553423#32,
  0x02053823#32,0x02053c23#32,0x00000293#32,0x04000593#32,0x04050613#32,0x00000073#32,0x000022b7#32,0xc4828067#32,
  0x0440006f#32,0x0040006f#32,0xd94ff1ef#32,0x419a82b3#32,0x01800313#32,0x0262d2b3#32,0xfff28293#32,0x080db303#32,
  0x088db383#32,0x020d8e13#32,0x01c38863#32,0x00028393#32,0x00030293#32,0x00038313#32,0x00128c93#32,0x00130c13#32,
  0x2b00006f#32,0x00fa0137#32,0x7c90106f#32]

def front : List (BitVec 32) := [0x4cd0306f#32] ++ (movedWords ++ List.replicate 17 0x00100073#32)

def lowerFolds (rest : List (BitVec 32)) :=
  front ++ (Fold91.Trace.Compact.heads ++ (Fold91.Trace.Compact.leafCode 0 ++ ([0x00008067#32] ++
    (holeWords ++ rest))))

theorem lower_length (rest : List (BitVec 32)) :
    (lowerFolds rest).length = 579 + rest.length := by
  simp only [lowerFolds,List.length_append,Fold91.Trace.Compact.heads_len,
    Fold91.Trace.leaf_length,List.length_cons,List.length_nil]
  change 181 + (20 + (78 + (1 + (299 + rest.length)))) = _
  omega

def lowerImage (resume batch : List (BitVec 32)) (main fail win : BitVec 32)
    (rest : List (BitVec 32)) (extra : List Byte) :=
  Twins.image resume batch main fail win (lowerFolds rest) extra

def foldEntry (l : Fin 4) : Word := Fold91.Trace.Compact.ordinary l

structure LowerAt (im : Image) : Prop where
  fold : ∀ l : Fin 4, CodeAt im (Fold91.Trace.Compact.core l) (Fold91.Trace.Compact.leafCode l)
  ret : ∀ l : Fin 4, CodeAt im (Fold91.next (Fold91.Trace.Compact.core l)
    (Fold91.Trace.Compact.leafCode l)) [0x00008067#32]
  front : CodeAt im 0x26fc front
  bank : CodeAt im 0x29d0 Fold91.Trace.Compact.heads
  walks : CodeAt im 0x4130 Fold91.Trace.Compact.walkWords
  hole : CodeAt im 0x2b5c holeWords

variable (resume batch : List (BitVec 32)) (main fail win : BitVec 32)
    (rest : List (BitVec 32)) (extra : List Byte)

theorem lower_size (space : resume.length+batch.length = 53) :
    (lowerImage resume batch main fail win rest extra).byteSize =
      134616 + 4*rest.length + extra.length := by
  rw [lowerImage,Twins.image_size _ _ _ _ _ _ _ space,lower_length]; omega

theorem lower_valid (space : resume.length+batch.length = 53)
    (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    (hb : 134616 + 4*rest.length + extra.length < MAX_PROGRAM_BYTES) :
    (lowerImage resume batch main fail win rest extra).Valid ⟨2754⟩ layout69 := by
  apply Twins.image_valid _ _ _ _ _ _ _ space he ha
  rw [lower_length]; omega

theorem lower_link (space : resume.length+batch.length = 53) (hb : 1529+rest.length < 2^32)
    (hs : (rest.drop 342).take 72 = Sr.CODE_sort)
    (hw : ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.WalkSharedAt rest 140) :
    let im := lowerImage resume batch main fail win rest extra
    LowerAt im ∧ Twins.SearchAt im ∧ Left.Marked im ∧ Guard.Lay im ∧
    CodeAt im 0x2414 Guard.pickCode ∧ CodeAt im Sr.UO.startPC [main] ∧
    CodeAt im outPC [fail] ∧ CodeAt im 0x26d0 [win] ∧ CodeAt im 0x3008 rest := by
  obtain ⟨search,mark,guard,pick,enter,stop,ok,code⟩ :=
    Twins.image_link resume batch main fail win (lowerFolds rest) extra space
      (by rw [lower_length]; omega)
      (by rw [show (lowerFolds rest).drop 921 = rest.drop 342 from rfl]; exact hs)
      (ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.WalkSharedAt.shift (fun _ => rfl) hw)
  unfold lowerFolds at code
  obtain ⟨fr,q⟩ := Fold91.split_code code
  obtain ⟨bank,q⟩ := Fold91.split_code q
  obtain ⟨leaf,q⟩ := Fold91.split_code q
  obtain ⟨ret0,q⟩ := Fold91.split_code q
  obtain ⟨hole,tail⟩ := Fold91.split_code q
  have walks : CodeAt (lowerImage resume batch main fail win rest extra) 0x4130
      Fold91.Trace.Compact.walkWords := by
    have hf : (rest.drop 1098).take 63 = Fold91.Trace.Compact.walkWords := hw.2.2
    have hl : 1098 + 63 ≤ rest.length := by
      have e := congrArg List.length hf
      simp only [List.length_take,List.length_drop,Fold91.Trace.Compact.walkWords_length] at e
      omega
    have a := ShrincsGolfCandidate.S2795.Machine.Base.CodeAt.sub tail 1098 63 hl
    rw [hf,show (Fold91.next (Fold91.next (Fold91.next (Fold91.next (Fold91.next 0x26fc front)
      Fold91.Trace.Compact.heads) (Fold91.Trace.Compact.leafCode 0)) [0x00008067#32]) holeWords +
        BitVec.ofNat 64 (4*1098) : Word) = 0x4130#64 from by decide] at a
    exact a
  exact ⟨⟨fun _ => leaf,fun _ => ret0,fr,bank,walks,hole⟩,search,mark,guard,pick,enter,stop,ok,tail⟩

end Survive.Link

theorem sign_fold_code {resume batch : List (BitVec 32)} {main fail win : BitVec 32}
    {rest : List (BitVec 32)} {extra : List Byte}
    (space : resume.length+batch.length = 53) (hb : 1529+rest.length < 2^32)
    (hs : (rest.drop 342).take 72 = Sr.CODE_sort)
    (hw : ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.WalkSharedAt rest 140) (l : Fin 4) (hl : l.val < 3) :
    ∃ entry : Word, CodeAt (Link.lowerImage resume batch main fail win rest extra)
      entry (Fold91.Trace.Compact.leafCode l) :=
  ⟨_,(Link.lower_link resume batch main fail win rest extra space hb hs hw).1.fold l⟩

end ShrincsGolfCandidate.S2769.Machine

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Link
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Fold91
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

theorem LowerAt.leaf_return {im : Image} {l : Fin 4} {tree lf src dst : Nat}
    {s : MachineState} {co : List Nat} (hc : LowerAt im) (hl : l.val < 3)
    (space : Space src dst) (hlo : lf < htN l) (pc : s.pc = foldEntry l)
    (mode : s.getReg .x8 = foldEntry l)
    (h : GenAt l tree lf src dst (startOf l co lf) 0 (fun _ _ => 0) s) :
    SimRun im s (htLeafM l tree lf co false) ((Trace.Compact.plainPrice l (row91 l).size).steps + 2)
      fun t y k => t.pc = s.getReg .x1 &&& ~~~1#64 ∧ y.1.length = 3 ∧ y.2 = [] ∧
        (∀ i < 3, NodeAt t (BitVec.ofNat 64 (dst+24*i)) (y.1.getD i 0)) ∧
        Buffers l tree 0 (fun _ _ => 0) t ∧ RegsPreserved Trace.Compact.clob s t ∧
        MemEqOutside (genRange dst) s t ∧ k = (Trace.Compact.plainPrice l (row91 l).size).add ⟨2,2,0,0⟩ := by
  have bound : htN l ≤ 1024 := (Sr.TopE.ht_rows _ l.isLt).2.1
  have bank := Trace.Compact.sites hc.bank hc.walks
  have pre := Trace.Compact.enter_mode (l := l) (tr := false) (Or.inr hl) bank pc
  let v := s.setPC (Trace.Compact.core l)
  have gv : GenAt l tree lf src dst (startOf l co lf) 0 (fun _ _ => 0) v :=
    Trace.Compact.leave_gen _ h
  have run := Trace.Compact.ordinary_leaf (tabBounds l) space (hlo.trans_le bound) bank rfl hl
    (show v.getReg .x8 = Trace.Compact.ordinary l from mode) (hc.fold l) rfl gv
  rw [show (Trace.Compact.plainPrice l (row91 l).size).steps + 2 =
    1 + (Trace.Compact.plainPrice l (row91 l).size).steps + 1 by omega]
  refine (SimRun.steps_then pre run).then_steps_var ?_
  rintro u y k ⟨_,⟨p,len,out,roots,bufs,regs,mem,rfl⟩,_,rfl⟩ _
  refine ⟨1,1,_,le_rfl,Steps.of_ret (hc.ret l) 0 rfl u (by simpa using p),?_,len,out,roots,?_,?_,?_,?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _
    rw [regs .x1 (by decide)]; rfl
  · exact bufs.keep (tabBounds l) ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  · exact fun r hr => regs r hr
  · exact fun a ha => mem a ha
  · simp only [ExecCost.add,ExecCost.mk.injEq]; omega

end ShrincsGolfCandidate.S2769.Machine.Survive.Link

namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv Survive Sr.UO Sr.UO.Retry

namespace Survive.Link
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

def savedFolds (rest : List (BitVec 32)) :=
  Fold91.Trace.flushCode ++ ([0x00008067#32] ++ rest)

theorem saved_length (rest : List (BitVec 32)) :
    (savedFolds rest).length = 2 + rest.length := by
  simp only [savedFolds,Fold91.Trace.flushCode,List.length_append,List.length_cons,List.length_nil]
  omega

def savedImage (resume batch : List (BitVec 32)) (main fail win : BitVec 32)
    (rest : List (BitVec 32)) (extra : List Byte) :=
  lowerImage resume batch main fail win (savedFolds rest) extra

def savedEntry (l : Fin 4) : Word := Fold91.Trace.Compact.saved l

structure SavedAt (im : Image) : Prop extends LowerAt im where
  flush : CodeAt im 0x3008 Fold91.Trace.flushCode
  done : CodeAt im 0x300c [0x00008067#32]

variable (resume batch : List (BitVec 32)) (main fail win : BitVec 32)
    (rest : List (BitVec 32)) (extra : List Byte)

theorem saved_size (space : resume.length+batch.length = 53) :
    (savedImage resume batch main fail win rest extra).byteSize =
      134624 + 4*rest.length + extra.length := by
  rw [savedImage,lower_size _ _ _ _ _ _ _ space,saved_length]; omega

theorem saved_valid (space : resume.length+batch.length = 53)
    (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    (hb : 134624 + 4*rest.length + extra.length < MAX_PROGRAM_BYTES) :
    (savedImage resume batch main fail win rest extra).Valid ⟨2754⟩ layout69 := by
  apply lower_valid _ _ _ _ _ _ _ space he ha
  rw [saved_length]; omega

theorem saved_link (space : resume.length+batch.length = 53) (hb : 1531+rest.length < 2^32)
    (hs : (rest.drop 340).take 72 = Sr.CODE_sort)
    (hw : ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.WalkSharedAt rest 138) :
    let im := savedImage resume batch main fail win rest extra
    SavedAt im ∧ Twins.SearchAt im ∧ Left.Marked im ∧ Guard.Lay im ∧
    CodeAt im 0x2414 Guard.pickCode ∧ CodeAt im Sr.UO.startPC [main] ∧
    CodeAt im outPC [fail] ∧ CodeAt im 0x26d0 [win] ∧ CodeAt im 0x3010 rest := by
  obtain ⟨lower,search,mark,guard,pick,enter,stop,ok,code⟩ :=
    lower_link resume batch main fail win (savedFolds rest) extra space
      (by rw [saved_length]; omega)
      (by rw [show (savedFolds rest).drop 342 = rest.drop 340 from rfl]; exact hs)
      (ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.WalkSharedAt.shift (fun _ => rfl) hw)
  unfold savedFolds at code
  obtain ⟨flush,q⟩ := Fold91.split_code code
  obtain ⟨done,tail⟩ := Fold91.split_code q
  exact ⟨⟨lower,flush,done⟩,search,mark,guard,pick,enter,stop,ok,tail⟩

end Survive.Link

variable {resume batch : List (BitVec 32)} {main fail win : BitVec 32}
    {rest : List (BitVec 32)} {extra : List Byte}

theorem sign_saved_code (space : resume.length+batch.length = 53)
    (hb : 1531+rest.length < 2^32) (hs : (rest.drop 340).take 72 = Sr.CODE_sort)
    (hw : ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.WalkSharedAt rest 138) (l : Fin 4) :
    ∃ entry : Word, CodeAt (Link.savedImage resume batch main fail win rest extra)
      entry (Fold91.Trace.Compact.leafCode l) :=
  ⟨_,(Link.saved_link resume batch main fail win rest extra space hb hs hw).1.fold l⟩

theorem sign_top_flush (space : resume.length+batch.length = 53)
    (hb : 1531+rest.length < 2^32) (hs : (rest.drop 340).take 72 = Sr.CODE_sort)
    (hw : ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.WalkSharedAt rest 138) :
    ∃ entry : Word, CodeAt (Link.savedImage resume batch main fail win rest extra)
      entry Fold91.Trace.flushCode :=
  ⟨_,(Link.saved_link resume batch main fail win rest extra space hb hs hw).1.flush⟩

end ShrincsGolfCandidate.S2769.Machine

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2769.Scheme
open Survive Survive.Link Packed

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

abbrev W := BitVec.ofNat 64

def callCode : List (BitVec 32) := [
  0x00005db7#32,0x900d8d93#32,0x00d00f93#32,0x00adb023#32,
  0x00bdb423#32,0x020db823#32,0x020dbc23#32,0x07cdb023#32,
  0x07ddb423#32,0x07edb823#32,0x07fdbc23#32,0xe18ff06f#32]

shrincs_block callBlock := symRun { noAlias := true } callCode 0x3090#64 12

structure Parent (s : MachineState) (U : Up) : Prop where
  header : s.getReg .x10 = W (TAG_H_WOTS + U.y * 2^8 + U.lf * 2^12)
  tree : s.getReg .x11 = W U.tree
  carry : s.getReg .x28 = W U.cr
  metadata : s.getReg .x29 = W U.m
  addr : U.m = RO_META + 128*U.y
  ro : Survive.RodataAt s

variable {im : Image} {s t : MachineState} {J : Job}

theorem call_run (hc : CodeAt im 0x3090 callCode) (pc : s.pc = 0x3090)
    {U : Up} {n : Nat} (a : Parent s U) (num : s.getReg .x30 = W n) :
    ∃ t, Steps im s 12 12 t ∧ t.pc = 0x26d4 ∧ RegsPreserved [.x27,.x31] s t ∧
      MemEqOutside [(UB,UB+128)] s t ∧ OfferFix U t ∧
      ub t 112 = W n ∧ ub t 120 = W SKIP_K := by
  have run := symRun_sound callBlock hc s pc (by
    simp only [Result.obligs,callBlock.res,Oblig.all])
  let t := callBlock.res.toState s
  have m : MemEqOutside [(UB,UB+128)] s t := by
    intro p h
    have low : p.toNat < UB ∨ UB+128 ≤ p.toNat := h _ (List.mem_cons_self ..)
    rw [show t = callBlock.res.toState s by rfl,Result.toState,SymState.toState_getMem,memEval_eq_of_ne]
    intro kv he
    simp only [callBlock.res,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro eq <;> subst p <;>
      simp only [Addr.eval] at low <;> revert low <;> decide
  refine ⟨t,run,rfl,SymState.regsPreserved rfl s _,m,⟨a.header,a.tree,rfl,rfl,a.carry,a.metadata,a.addr,?_⟩,
    num,rfl⟩
  apply ro_frame a.ro m
  simp [UB,RO_FOLD_ODD]

theorem input (hc : CodeAt im 0x3090 callCode) (pc : s.pc = 0x3090)
    (a : Parent s J.U) (num : s.getReg .x30 = W J.n)
    (rows : LinearRows J.d s) (ends : StagedEnds J.d s J.ends)
    (sp : s.getReg .x2 = W J.F) (tree : s.getReg .x12 = W J.d.tree)
    (first : s.getReg .x6 = W (J.d.bucket 1)) (last : s.getReg .x7 = W J.d.clearEnd)
    (zero : ∀ i, 1 ≤ i → i < 2*J.d.width →
      s.getMem (W (stateAddr i+24)) = 0 ∧ s.getMem (W (stateAddr i+32)) = 0) :
    ∃ t, Steps im s 12 12 t ∧ t.pc = 0x26d4 ∧
      MemEqOutside [(UB,UB+128)] s t ∧ Twins.Input J t := by
  obtain ⟨t,run,pt,gt,mem,fix,offers,skips⟩ := call_run hc pc a num
  have b := J.d.bounds
  have row (i : Nat) (ih : i < 2*J.d.width) (x : Nat) (hx : x < 64) :
      t.getMem (BitVec.ofNat 64 (stateAddr i+x)) = s.getMem (BitVec.ofNat 64 (stateAddr i+x)) := by
    apply mem
    rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    simp [UB,stateAddr]; omega
  have base (i : Nat) (ih : i < 2*J.d.width) :
      t.getMem (BitVec.ofNat 64 (stateAddr i)) = s.getMem (BitVec.ofNat 64 (stateAddr i)) := row i ih 0 (by decide)
  refine ⟨t,run,pt,mem,⟨⟨?_,?_,?_⟩,⟨ends.size,?_⟩,fix,(gt _ (by decide)).trans sp,offers,skips,
    (gt _ (by decide)).trans tree,(gt _ (by decide)).trans first,(gt _ (by decide)).trans last,?_⟩⟩
  · intro i il ih
    rw [base i ih,row i ih 8 (by decide)]; exact rows.slots i il ih
  · intro i il ih
    dsimp only
    rw [row i ih 16 (by decide),row i ih 40 (by decide)]; exact rows.tip i il ih
  · intro i il ih
    obtain ⟨c,m,r,z,h⟩ := rows.join i il ih
    have hi : i < 2*J.d.width := by omega
    rw [row i hi 40 (by decide),row i hi 16 (by decide)]
    refine ⟨c,m,⟨r.align,r.bound,?_,?_,?_⟩,z,h⟩
    · rw [base i hi]; exact r.modulus
    · rw [row i hi 8 (by decide)]; exact r.buckets
    · rw [row i hi 48 (by decide)]; exact r.radix
  · intro lf hl j hj
    have keep (d : Nat) (hd : d ≤ 16) :
        t.getMem (W (0xd4000+72*lf+24*j)+W d) = s.getMem (W (0xd4000+72*lf+24*j)+W d) := by
      apply mem
      rw [W,← BitVec.ofNat_add,bv_ofNat_toNat_of_lt (by omega)]
      simp [UB]; omega
    obtain ⟨x,y,z⟩ := ends.mem lf hl j hj
    have e := keep 0 (by decide)
    simp only [W,BitVec.add_zero] at e
    exact ⟨e.trans x,(keep 8 (by decide)).trans y,(keep 16 (by decide)).trans z⟩
  · intro i il ih
    rw [Twins.W,row i ih 24 (by decide),row i ih 32 (by decide)]
    exact zero i il ih

end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Lower

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2769.Scheme
open Survive Survive.Link Packed

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

def books := Setup.book 0 ++ (Setup.book 1 ++ (Setup.book 2 ++ Setup.book 3))

def offset (l : Fin 4) : Nat := match l.val with
  | 0 => 0 | 1 => 672 | 2 => 1600 | _ => 2272

def addr (l : Fin 4) := RO_SEARCH_F - 3136 + offset l

theorem books_length : books.length = 3136 := by
  simp only [books,List.length_append,Setup.book_length]; rfl

theorem addr_ok (l : Fin 4) :
    addr l % 8 = 0 ∧ 0x60000 ≤ addr l ∧ addr l + (Setup.book l).length ≤ MEMORY_BYTES := by
  rw [Setup.book_length]
  fin_cases l <;> decide

private theorem slice {a n z : Nat} {xs ys : List Byte} {s : MachineState}
    (h : DataAt xs a s) (ha : a+n = z) (hn : n%8 = 0)
    (part : xs.drop n = ys) : DataAt ys z s := by
  subst ys z
  intro i hi
  rw [List.length_drop] at hi
  have hw := h (n/8+i) (by omega)
  rw [show 8*(n/8+i) = n+8*i by omega,← Nat.add_assoc,← List.drop_drop] at hw
  exact hw

theorem loaded {body : List (BitVec 32)} {extra : List Byte} {s : MachineState}
    (he : extra.length ≤ 60640) (ha : extra.length%16 = 0)
    (h : DataAt (convertImage body (extra ++ books)).data
      (dataBase (convertImage body (extra ++ books))) s) (l : Fin 4) :
    DataAt (Setup.book l) (addr l) s := by
  have len : (extra ++ books).length = extra.length+3136 := by rw [List.length_append,books_length]
  obtain ⟨_,_,_,pos,_⟩ := Link.linked (conversions body) (extra ++ books) (by omega) (by omega)
  let a := dataBase (convertImage body (extra ++ books))
  change a+74624+(extra ++ books).length = RO_SEARCH_F at pos
  let pre := (Ntt.data ++ List.replicate 8 (0 : Byte)) ++ extra
  have size : pre.length = 74624+extra.length := by
    rw [List.length_append,List.length_append,List.length_replicate,Ntt.data_length]
  let rest := fTables ++ (offerBytes ++ verifyData)
  have tail : DataAt (books ++ rest) (RO_SEARCH_F - 3136) s := by
    apply slice (n := pre.length) h (by change a+pre.length = _; omega) (by omega)
    change (((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ ((extra ++ books) ++ fTables)) ++
      (offerBytes ++ verifyData)).drop pre.length = _
    rw [← List.append_assoc (Ntt.data ++ _) (extra ++ books),
        ← List.append_assoc (Ntt.data ++ _) extra, List.append_assoc pre books fTables,
        List.append_assoc pre, List.drop_left,List.append_assoc]
  have atBook : DataAt (Setup.book l ++ (books.drop (offset l+(Setup.book l).length) ++ rest))
      (addr l) s := by
    apply slice (n := offset l) tail rfl (by fin_cases l <;> decide)
    have h0 : (Setup.book 0).length = 672 := rfl
    have h1 : (Setup.book 1).length = 928 := rfl
    have h2 : (Setup.book 2).length = 672 := rfl
    have h3 : (Setup.book 3).length = 864 := rfl
    have part : ∃ u v, books = u ++ (Setup.book l ++ v) ∧ u.length = offset l := by
      fin_cases l
      · exact ⟨[],_,rfl,rfl⟩
      · exact ⟨Setup.book 0,_,rfl,h0⟩
      · exact ⟨Setup.book 0 ++ Setup.book 1,Setup.book 3,by simp [books,List.append_assoc],by rw [List.length_append,h0,h1]; rfl⟩
      · exact ⟨Setup.book 0 ++ (Setup.book 1 ++ Setup.book 2),[],by simp [books,List.append_assoc],
          by rw [List.length_append,List.length_append,h0,h1,h2]; rfl⟩
    obtain ⟨u,v,eq,sz⟩ := part
    rw [eq,← sz,List.append_assoc,List.drop_left,← List.drop_drop,List.drop_left,List.drop_left,List.append_assoc]
  intro i hi
  have r := atBook i (by rw [List.length_append]; omega)
  rw [List.drop_append_of_le_length hi.le,List.take_append_of_le_length (by
    rw [List.length_drop]; have := Setup.book_length l; omega)] at r
  exact r

open Survive.Fold91.Trace.TopLoop (Sites)

def topArgs : List (BitVec 32) := [0x00ff31b7#32,0x25018193#32,0x00000613#32]
def exhausted : List (BitVec 32) := [0xdf1fe06f#32,0x00000c93#32]

def bodyCode (rest : List (BitVec 32)) :=
  Setup.program ++ (callCode ++ (Fold91.Trace.TopLoop.code ++
    (topArgs ++ (Setup.topProgram ++ ([0x0190006f#32] ++ (walkCode ++ ([0x6640006f#32] ++
      (walkTailCode ++ (exhausted ++ rest)))))))))

structure At (im : Image) : Prop where
  folds : SavedAt im
  search : Twins.SearchAt im
  init : CodeAt im 0x3010 Setup.program
  call : CodeAt im 0x3090 callCode
  cache : CodeAt im 0x30c0 Fold91.Trace.TopLoop.code
  args : CodeAt im 0x3180 topArgs
  top : CodeAt im 0x318c Setup.topProgram
  pre : CodeAt im 0x3234 [0x0190006f#32]
  walk : CodeAt im 0x3238 walkCode
  jw : CodeAt im 0x33dc [0x6640006f#32]
  tail : CodeAt im 0x33e0 walkTailCode
  miss : CodeAt im 0x3478 exhausted

section
variable (resume batch : List (BitVec 32)) (main fail win : BitVec 32)
    (rest : List (BitVec 32)) (extra : List Byte)

def image := savedImage resume batch main fail win (bodyCode rest) (extra ++ books)

theorem length : (bodyCode rest).length = 284+rest.length := by
  simp only [bodyCode,List.length_append,walk_length,show walkTailCode.length = 38 from rfl,
    List.length_cons,List.length_nil,
    show Fold91.Trace.TopLoop.code.length = 48 from rfl,show topArgs.length = 3 from rfl,
    show exhausted.length = 2 from rfl,show Setup.program.length = 32 from rfl,
    show callCode.length = 12 from rfl,show Setup.topProgram.length = 42 from rfl]
  omega

theorem size (space : resume.length+batch.length = 53) :
    (image resume batch main fail win rest extra).byteSize = 138896 + 4*rest.length + extra.length := by
  rw [image,saved_size _ _ _ _ _ _ _ space,length,List.length_append,books_length]; omega

theorem valid (space : resume.length+batch.length = 53) (he : extra.length ≤ 60640)
    (ha : extra.length%16 = 0) (hb : 138896 + 4*rest.length + extra.length < MAX_PROGRAM_BYTES) :
    (image resume batch main fail win rest extra).Valid ⟨2754⟩ layout69 := by
  apply saved_valid _ _ _ _ _ _ _ space <;> rw [List.length_append,books_length]
  · omega
  · omega
  rw [length]; omega

theorem linked (space : resume.length+batch.length = 53) (hb : 1815+rest.length < 2^32)
    (hs : (rest.drop 56).take 72 = CODE_sort) (hr : rest.take 1 = [0xdfdfe06f#32])
    (hst : (rest.drop 368).take 5 = ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.stubWords)
    (hfw : (rest.drop 812).take 63 = Fold91.Trace.Compact.walkWords) :
    let im := image resume batch main fail win rest extra
    At im ∧ Left.Marked im ∧ Guard.Lay im ∧ CodeAt im 0x2414 Guard.pickCode ∧
    CodeAt im Sr.UO.startPC [main] ∧ CodeAt im outPC [fail] ∧ CodeAt im 0x26d0 [win] ∧
    CodeAt im 0x3480 rest := by
  obtain ⟨folds,search,mark,guard,pick,enter,stop,ok,code⟩ :=
    saved_link resume batch main fail win (bodyCode rest) (extra ++ books) space (by rw [length]; omega)
      (by rw [show (bodyCode rest).drop 340 = rest.drop 56 from rfl]; exact hs)
      ⟨by rw [show ((bodyCode rest).drop 138).take 147 =
        walkWords 0x6640006f#32 ++ (exhausted ++ rest.take 1) from rfl,hr]; rfl,
       by rw [show ((bodyCode rest).drop (138+514)).take 5 = (rest.drop 368).take 5 from rfl]; exact hst,
       by rw [show ((bodyCode rest).drop (138+958)).take 63 = (rest.drop 812).take 63 from rfl]; exact hfw⟩
  unfold bodyCode at code
  obtain ⟨init,q⟩ := Fold91.split_code code
  obtain ⟨call,q⟩ := Fold91.split_code q
  obtain ⟨cache,q⟩ := Fold91.split_code q
  obtain ⟨args,q⟩ := Fold91.split_code q
  obtain ⟨top,q⟩ := Fold91.split_code q
  obtain ⟨pre,q⟩ := Fold91.split_code q
  obtain ⟨walk,q⟩ := Fold91.split_code q
  obtain ⟨jw,q⟩ := Fold91.split_code q
  obtain ⟨wt,q⟩ := Fold91.split_code q
  obtain ⟨miss,tail⟩ := Fold91.split_code q
  exact ⟨⟨folds,search,init,call,cache,args,top,pre,walk,jw,wt,miss⟩,mark,guard,pick,enter,stop,ok,tail⟩

end

open ShrincsGolfCandidate.S2795.Machine.Specs

def writes (J : Job) := (UB,UB+128) :: Twins.writes J

theorem keep_offer {s t : MachineState} {J : Job} (v : J.Valid)
    (a : OfferFix J.U s) (fr : MemEqOutside (Twins.writes J) s t) :
    OfferFix J.U t := by
  have lo := v.low
  have hi := v.high
  have b := J.d.bounds
  have lim : 0x100000 ≤ MS_TAB_END := by decide
  have read (k : Nat) (h : k = 0 ∨ k = 8 ∨ k = 48 ∨ k = 56 ∨ k = 96 ∨ k = 104) :
      ub t k = ub s k := by
    apply fr
    rw [bv_ofNat_toNat_of_lt (by unfold UB; omega)]
    simp [Twins.writes,Job.writes,rootRange,Twins.ranges,Twins.cell,stateAddr,UB]; omega
  refine ⟨(read _ (by decide)).trans a.hd,(read _ (by decide)).trans a.tree,
    (read _ (by decide)).trans a.z6,(read _ (by decide)).trans a.z7,
    (read _ (by decide)).trans a.cr,(read _ (by decide)).trans a.m,a.addr,?_⟩
  apply ro_frame a.ro fr
  simp [Twins.writes,Job.writes,rootRange,Twins.ranges,Twins.cell,stateAddr,UB,RO_FOLD_ODD] at hi ⊢
  omega

theorem search_run_fixed {im : Image} {s : MachineState} {J : Job} (hc : At im) (pc : s.pc = 0x3010)
    (v : J.Valid) (lower : J.d.layer.val < 3) (hd : J.d = Setup.plan J.d.layer J.d.tree)
    (reg : s.getReg .x3 = W (addr J.d.layer)) (read : DataAt (Setup.book J.d.layer) (addr J.d.layer) s)
    (a : Parent s J.U) (ends : StagedEnds J.d s J.ends)
    (sp : s.getReg .x2 = W J.F) (tree : s.getReg .x12 = W J.d.tree) :
    SimRun im s (fullUP J.ctx J.judge (htShape J.d.layer) J.k)
      (8+Setup.cost J.d.layer.val+12 + (Twins.initCost J.d + Twins.budget J))
      fun t y c => OfferFix J.U t ∧ MemEqOutside (writes J) s t ∧ Twins.ResultAt J t y ∧
        c.blocks ≤ (htShape J.d.layer).lazyHard (fun _ => 1) J.k + mTop J.d.layer ∧
        c.cycles + 104568 ≤ SFit.lists J.d.layer + (130+104)*mTop J.d.layer + 14*13000 := by
  obtain ⟨al,lo,hi⟩ := addr_ok J.d.layer
  obtain ⟨u,ru,pu,gu,mu,rows,empty,x,y,num⟩ := Setup.prepare hc.init pc J.d.layer J.d.tree al lo hi reg read
  rw [← hd] at mu rows empty x y
  have parent : Parent u J.U := by
    refine ⟨(gu _ (by decide)).trans a.header,(gu _ (by decide)).trans a.tree,
      (gu _ (by decide)).trans a.carry,(gu _ (by decide)).trans a.metadata,a.addr,?_⟩
    apply ro_frame a.ro mu
    have := J.d.bounds
    simp [RO_FOLD_ODD]; omega
  have nn : u.getReg .x30 = W J.n := by rw [(v.caps lower).1]; exact num
  obtain ⟨w,rw',pw,mw,arg⟩ := input (J:=J) hc.call pu parent nn rows (Setup.staged ends mu)
    ((gu _ (by decide)).trans sp) ((gu _ (by decide)).trans tree) x y empty
  have run := Twins.clear_search hc.search v lower pw arg
  refine SimRun.conseq (SimRun.steps_then (ru.trans rw') run) le_rfl ?_
  rintro t y c ⟨c',⟨mem,exit,blocks,cyc⟩,_,rfl⟩ _
  refine ⟨keep_offer v arg.fix mem,?_,exit,by simpa only [ExecCost.add,Nat.zero_add] using blocks,?_⟩
  · intro p out
    rw [mem p (fun r hr => out r (List.mem_cons_of_mem _ hr)),mw p (by
      intro r hr
      simp only [List.mem_singleton] at hr
      subst r
      exact out _ (List.mem_cons_self ..)),mu p (by
      intro r hr
      simp only [List.mem_singleton] at hr
      subst r
      exact out _ (by simp [writes,Twins.writes,Job.writes]))]
  · have := Setup.cost_bound J.d.layer.isLt
    simp only [ExecCost.add]; omega

theorem search_run {im : Image} {s : MachineState} {J : Job} (hc : At im) (pc : s.pc = 0x3010)
    (v : J.Valid) (lower : J.d.layer.val < 3) (hd : J.d = Setup.plan J.d.layer J.d.tree)
    (reg : s.getReg .x3 = W (addr J.d.layer)) (read : DataAt (Setup.book J.d.layer) (addr J.d.layer) s)
    (a : Parent s J.U) (ends : StagedEnds J.d s J.ends)
    (sp : s.getReg .x2 = W J.F) (tree : s.getReg .x12 = W J.d.tree) :
    SimRun im s (fullUP J.ctx J.judge (htShape J.d.layer) J.k)
      (8+Setup.cost J.d.layer.val+12 + (Twins.initCost J.d + Twins.budget J))
      fun t y c => MemEqOutside (writes J) s t ∧ Twins.ResultAt J t y ∧
        c.blocks ≤ (htShape J.d.layer).lazyHard (fun _ => 1) J.k + mTop J.d.layer ∧
        c.cycles + 104568 ≤ SFit.lists J.d.layer + (130+104)*mTop J.d.layer + 14*13000 := by
  exact (search_run_fixed hc pc v lower hd reg read a ends sp tree).conseq le_rfl
    (fun _ _ _ post _ => post.2)

theorem top_run {im : Image} {s : MachineState} {tree m n : Nat} {ends : List (List Node)}
    {l r : Tr} {done : MachineState → Option (VT × VT) → Prop}
    (hc : At im) (hp : s.pc = 0x318c) (reg : s.getReg .x3 = W (addr 3))
    (h : DataAt (Setup.book 3) (addr 3) s)
    (word : s.getReg .x12 = W tree) (e : StagedEnds Setup.d3.top s ends)
    (shape : htShape 3 = .join m n l r)
    (exits : TopE.Handlers im 0x3238 s tree ends m n l r done) :
    SimRun im s (searchP (htCtx 3 tree ends) (htShape 3) (htHeight 3)) (SFit.lists 3)
      fun t z c => done t z ∧ (∀ p, z = some p → FitPair (htShape 3) p) ∧
        c.blocks ≤ 111744 ∧ c.cycles ≤ SFit.lists 3 := by
  obtain ⟨al,lo,hi⟩ := addr_ok 3
  exact TopE.top_sim TopE.room3.1 shape
    (TopE.ms_core hc.top hc.walk (fun u pu => by
      have r := ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.jump hc.pre 0x818#21 rfl pu
      rwa [show (0x3234 : Word) + signExtend21 0x818#21 = 0x3a4c from by decide] at r)
      hc.search.retry.entry hp al lo hi reg h word e shape exits)

theorem loaded_image {resume batch : List (BitVec 32)} {main fail win : BitVec 32}
    {rest : List (BitVec 32)} {extra : List Byte} {s : MachineState}
    (he : extra.length ≤ 60640) (ha : extra.length%16 = 0)
    (h : DataAt (image resume batch main fail win rest extra).data
      (dataBase (image resume batch main fail win rest extra)) s) (l : Fin 4) :
    DataAt (Setup.book l) (addr l) s := by
  exact loaded (body := wotsBody offerPre (fallbackMid resume batch)
    (signPost (Retry.exits main 0x51c0006f) (Retry.body fail 0x2980006f (Guard.block
      (Left.driver 0x07c0006f 0x0880006f (Left.markCode (Twins.code ++
        Twins.start win (lowerFolds (savedFolds (bodyCode rest)))))))))) he ha h l

def parent (l : Fin 4) (tr lf cr : Nat) : Up :=
  ⟨l.val+1,tr,lf,cr,RO_META+128*(l.val+1)⟩

theorem parent_ok {l : Fin 4} {tr lf cr : Nat} (hl : l.val < 3)
    (le : lf < htN (l.val+1)) (carry : cr < htCarryT (l.val+1)) :
    UpOK (parent l tr lf cr) := by
  have hy : l.val+1 < 4 := by omega
  refine ⟨⟨Nat.zero_le _,hy⟩,?_,?_,?_⟩
  · exact lt_of_lt_of_le le ((by decide : ∀ i < 4, htN i ≤ 4096) _ hy)
  · exact lt_of_lt_of_le carry ((by decide : ∀ i < 4, htCarryT i ≤ 2^64) _ hy)
  · simp only [parent]; fin_cases l <;> decide

theorem split_shape (l : Fin 4) : ∃ m left right, htShape l = .join m (mTop l) left right := by
  fin_cases l <;> simp only [htShape,htHeight] <;> rw [shape,if_neg (by decide)] <;>
    exact ⟨_,_,_,rfl⟩

def price (l : Fin 4) := SFit.lists l + (130+104)*mTop l + 14*13000

def frame (d : WalkPlan) (F : Nat) :=
  (UB,UB+128) :: ([(0x1000,0x1060),(0x40000,d.rowEnd),(0x700000,d.limit)] ++
    rootRange F ++ Twins.ranges d)

private theorem fuel_bound {w x y z u p : Nat} (a : w + 130*x + y + 2000000 ≤ p)
      (b : z ≤ 1769479) (c : u ≤ 25933) : 8+u+12 + (z + (w + (y + 100000))) ≤ p := by
  calc
    _ ≤ 8+25933+12 + (1769479+(w+(y+100000))) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl c) le_rfl) (Nat.add_le_add b le_rfl)
    _ = w+y+(8+25933+12+1769479+100000) := by ac_rfl
    _ ≤ w + 130*x + y + 2000000 :=
      Nat.add_le_add (Nat.add_le_add (Nat.le_add_right _ _) le_rfl) (by decide)
    _ ≤ _ := a

theorem fuel {J : Job} (v : J.Valid) (hl : J.d.layer.val < 3) :
    8+Setup.cost J.d.layer.val+12 + (Twins.initCost J.d + Twins.budget J) ≤ price J.d.layer := by
  exact fuel_bound (v.room hl) (Twins.init_cost v.plan hl) (Setup.cost_bound J.d.layer.isLt)

theorem msU_run_fixed {im : Image} {s : MachineState} {l : Fin 4} {tree tr lf cr F : Nat}
    {ends : List (List Node)} (hc : At im) (pc : s.pc = 0x3010)
    (hl : l.val < 3) (le : lf < htN (l.val+1)) (carry : cr < htCarryT (l.val+1))
    (reg : s.getReg .x3 = W (addr l)) (read : DataAt (Setup.book l) (addr l) s)
    (a : Parent s (parent l tr lf cr)) (staged : StagedEnds (Setup.plan l tree) s ends)
    (sp : s.getReg .x2 = W F) (al : F%8 = 0) (lo : MS_TAB_END+48 ≤ F)
    (hi : F+144 ≤ 0xfa0000) (word : s.getReg .x12 = W tree) :
    SimRun im s (fullUP (upCtx (htCtx l tree ends) (htHeight l) (l.val+1) tr lf)
      (accU (skipOK (l.val+1)) (l.val+1) cr) (htShape l) (htHeight l)) (price l)
      fun t y c => OfferFix (parent l tr lf cr) t ∧ MemEqOutside (frame (Setup.plan l tree) F) s t ∧ t.getReg .x2 = s.getReg .x2 ∧
        c.blocks ≤ (htShape l).lazyHard (fun _ => 1) (htHeight l) + mTop l ∧
        c.cycles + 104568 ≤ price l ∧
        match y with
        | none => t.pc = outPC ∧ t.getReg .x10 = 0
        | some (p,ans) => t.pc = 0x26d0 ∧ t.getReg .x10 = 1 ∧ PairAt t 0x60000 (htShape l) p ∧
            WDigs t ((decodeHWotsTarget (l.val+1) cr ans).getD []) (htL (l.val+1)) := by
  obtain ⟨m,left,right,eq⟩ := split_shape l
  let J : Job := ⟨Setup.plan l tree,parent l tr lf cr,ends,F,m,mTop l,left,right⟩
  have v : J.Valid := ⟨Setup.plan_valid l tree,eq,parent_ok hl le carry,al,lo,hi⟩
  have run := search_run_fixed (J := J) hc pc v hl rfl reg read a staged sp word
  refine SimRun.conseq run ?_ ?_
  · exact fuel v hl
  · rintro t y c ⟨fixed,mem,⟨stack,exit⟩,blocks,cyc⟩ _
    exact ⟨fixed,mem,stack.trans sp.symm,blocks,cyc,exit⟩


theorem msU_run {im : Image} {s : MachineState} {l : Fin 4} {tree tr lf cr F : Nat}
    {ends : List (List Node)} (hc : At im) (pc : s.pc = 0x3010)
    (hl : l.val < 3) (le : lf < htN (l.val+1)) (carry : cr < htCarryT (l.val+1))
    (reg : s.getReg .x3 = W (addr l)) (read : DataAt (Setup.book l) (addr l) s)
    (a : Parent s (parent l tr lf cr)) (staged : StagedEnds (Setup.plan l tree) s ends)
    (sp : s.getReg .x2 = W F) (al : F%8 = 0) (lo : MS_TAB_END+48 ≤ F)
    (hi : F+144 ≤ 0xfa0000) (word : s.getReg .x12 = W tree) :
    SimRun im s (fullUP (upCtx (htCtx l tree ends) (htHeight l) (l.val+1) tr lf)
      (accU (skipOK (l.val+1)) (l.val+1) cr) (htShape l) (htHeight l)) (price l)
      fun t y c => MemEqOutside (frame (Setup.plan l tree) F) s t ∧ t.getReg .x2 = s.getReg .x2 ∧
        c.blocks ≤ (htShape l).lazyHard (fun _ => 1) (htHeight l) + mTop l ∧
        c.cycles + 104568 ≤ price l ∧
        match y with
        | none => t.pc = outPC ∧ t.getReg .x10 = 0
        | some (p,ans) => t.pc = 0x26d0 ∧ t.getReg .x10 = 1 ∧ PairAt t 0x60000 (htShape l) p ∧
            WDigs t ((decodeHWotsTarget (l.val+1) cr ans).getD []) (htL (l.val+1)) := by
  exact (msU_run_fixed hc pc hl le carry reg read a staged sp al lo hi word).conseq le_rfl
    (fun _ _ _ post _ => post.2)

open ShrincsGolfCandidate.S2795.Scheme (seqM)

theorem At.sites {im : Image} (h : At im) : Sites im :=
  ⟨Fold91.Trace.Compact.sites h.folds.bank h.folds.walks,h.folds.fold 3,h.folds.ret 3,h.folds.flush,h.folds.done⟩

shrincs_block topArgsBlock := symRun {} topArgs 0x3180#64 3

theorem top_args {im : Image} {s : MachineState} (hc : At im) (pc : s.pc = 0x3180) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = 0x318c ∧ t.getReg .x3 = W (addr 3) ∧
      t.getReg .x12 = 0 ∧ t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  refine ⟨_,symRun_sound topArgsBlock hc.args s pc (by
    simp only [Result.obligs,topArgsBlock.res,Oblig.all]),rfl,rfl,rfl,rfl,fun _ => rfl⟩


theorem keep_book {s t : MachineState} (h : DataAt (Setup.book 3) (addr 3) s)
    (fr : MemEqOutside (Fold91.Trace.TopLoop.rows 0) s t) :
    DataAt (Setup.book 3) (addr 3) t := by
  intro i hi
  rw [fr, h i hi]
  have bound := (addr_ok 3).2.2
  rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at bound; omega)]
  change ∀ r ∈ [(0xd4000,0xdb3e0),(0x100000,0x6fe5d0),(0x1000,0x1060),(0x3600,0x38d0)],
    addr 3 + 8*i < r.1 ∨ r.2 ≤ addr 3 + 8*i
  have ha : addr 3 = 0xff3250 := rfl
  simp [ha]; omega

theorem cache_run {im : Image} {s : MachineState} {co : List Nat} (hc : At im) (pc : s.pc = 0x30c0)
    (start : Fold91.Trace.TopLoop.Starts co s) (ro : Survive.RodataAt s)
    (read : DataAt (Setup.book 3) (addr 3) s) :
    SimRun im s (seqM (fun j => Sparse.leafM j co) (htN 3) 0) (13482057+3) fun t ys k =>
      t.pc = 0x318c ∧ t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x3 = W (addr 3) ∧
      t.getReg .x12 = 0 ∧ DataAt (Setup.book 3) (addr 3) t ∧
      MemEqOutside (Fold91.Trace.TopLoop.rows 0) s t ∧ StagedEnds Setup.d3.top t (ys.map Prod.fst) ∧
      Fold91.Trace.TopLoop.CacheAt t (ys.map Prod.snd) ∧
      (∀ b ≥ 56, (t.getMem (W (SFit.cacheEnd-8))).getLsbD b = false) ∧
      k = ⟨13482060,63744000,380688,380688⟩ := by
  refine (Fold91.Trace.TopLoop.run hc.sites hc.cache pc start (Fold91.loaded ro 3)).then_steps_var ?_
  rintro u ys k ⟨pu,sp,m,e,c,pad,rfl⟩ _
  obtain ⟨t,run,pt,a,b,stack,mem⟩ := top_args hc pu
  have frame : MemEqOutside (Fold91.Trace.TopLoop.rows 0) s t :=
    fun p h => (mem p).trans (m p h)
  refine ⟨3,3,t,le_rfl,run,pt,stack.trans sp,a,b,keep_book read frame,frame,⟨?_,?_⟩,
    c.keep (fun p _ _ => mem p),?_,rfl⟩
  · intro i hi
    exact (e.2 i hi).1
  · intro i hi j hj
    have root := (e.2 i hi).2 j hj
    simp only [NodeAt,mem]
    exact root
  · intro i hi
    rw [mem]; exact pad i hi

end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Lower

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2769.Scheme
open Survive Survive.Link Packed

set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open OracleComp ShrincsGolfCandidate.S2795.Machine.Specs

def route (stop : BitVec 32) (rest : List (BitVec 32)) := 0xdfdfe06f#32 :: stop :: rest

theorem route_sort (stop w : BitVec 32) (tail : List (BitVec 32)) :
    ((route stop (Sr.TopE.Select.code w tail)).drop 56).take 72 = CODE_sort := rfl

theorem route_head (stop : BitVec 32) (rest : List (BitVec 32)) :
    (route stop rest).take 1 = [0xdfdfe06f#32] := rfl

theorem routed {im : Image} {stop : BitVec 32} {rest : List (BitVec 32)}
    (_hc : At im) (tail : CodeAt im 0x3480 (route stop rest)) :
    CodeAt im 0x3480 [0xdfdfe06f#32] ∧ CodeAt im 0x3484 [stop] ∧ CodeAt im 0x3488 rest := by
  change CodeAt im 0x3480 ([0xdfdfe06f#32] ++ ([stop] ++ rest)) at tail
  obtain ⟨j,h⟩ := Fold91.split_code tail
  obtain ⟨p,q⟩ := Fold91.split_code h
  exact ⟨j,p,q⟩

def searchFrame := [(0x1000,0x1060),(0x40000,0x100000),(0x700000,0xfa0000)]

def Driver (im : Image) (sp : Word) : Prop :=
  ∀ (u : MachineState) (ys : List (List Node)) (m n : Nat) (l r : Tr),
    htShape 3 = .join m n l r → u.getReg .x2 = sp →
    TopE.Handlers im 0x3238 u 0 ys m n l r
      (fun t z => TopE.Picked 0x3484 sp t z ∧ MemEqOutside searchFrame u t)

def Scatter (im : Image) (s : MachineState) (seed : BitVec 128) (steps : Nat) :=
  SimRun im s (coefsM seed 3 0) steps fun a co c =>
    a.pc = 0x30c0 ∧ a.getReg .x2 = s.getReg .x2 ∧ MemEqOutside (SFit.treeFrame 3 false) s a ∧
    Fold91.Trace.TopLoop.Starts co a ∧ Survive.RodataAt a ∧ DataAt (Setup.book 3) (addr 3) a ∧
    c.cycles + 63744000 ≤ SFit.fresh 3 ∧ c.blocks ≤ 166

theorem leaves_run {im : Image} {s : MachineState} {seed : BitVec 128} {steps : Nat}
    (hc : At im) (pre : Scatter im s seed steps) :
    SimRun im s (Sparse.leavesM seed) (steps+(13482057+3)) fun t ys k =>
      t.pc = 0x318c ∧ t.getReg .x3 = W (addr 3) ∧ t.getReg .x12 = 0 ∧
      DataAt (Setup.book 3) (addr 3) t ∧ StagedEnds Setup.d3.top t (ys.map Prod.fst) ∧
      Fold91.Trace.TopLoop.CacheAt t (ys.map Prod.snd) ∧
      SFit.treePost 3 false s t k.cycles ∧ k.blocks ≤ 380854 := by
  unfold Sparse.leavesM
  refine ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.SimRun.bind_flat pre ?_
  rintro a co c ⟨pc,sp,fr,st,ro,read,cap,b⟩ _
  refine (cache_run hc pc st ro read).conseq le_rfl ?_
  rintro t ys k ⟨p,stack,x,y,h,m,e,save,_,rfl⟩ _
  refine ⟨p,x,y,h,e,save,⟨stack.trans sp,cap,fr.trans (m.mono ?_)⟩,Nat.add_le_add_right b 380688⟩
  intro z hz
  simp [Fold91.Trace.TopLoop.rows,Fold91.Trace.TopLoop.dst,Fold91.Trace.slab,
    Fold91.Trace.isTop,Fold91.chRng,SFit.treeFrame] at hz ⊢
  omega

theorem tree_run {im : Image} {s : MachineState} {seed : BitVec 128} {steps : Nat}
    {stop : BitVec 32} {rest : List (BitVec 32)}
    (hc : At im) (tail : CodeAt im 0x3480 (route stop rest))
    (pre : Scatter im s seed steps) (driver : Driver im (s.getReg .x2)) :
    SimRun im s (Sparse.treeM searchP seed) (steps+(13482057+3)+SFit.lists 3) fun t z c =>
      TopE.Picked 0x3484 (s.getReg .x2) t z.1.top ∧
      (∀ p, z.1.top = some p → FitPair (htShape 3) p) ∧ Fold91.Trace.TopLoop.CacheAt t z.2 ∧
      MemEqOutside (SFit.treeFrame 3 false ++ searchFrame) s t ∧
      c.blocks ≤ 492598 ∧ c.cycles ≤ SFit.layer 3 := by
  unfold Sparse.treeM
  refine ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.SimRun.bind_flat (leaves_run hc pre) ?_
  rintro u ys k ⟨pc,x,y,h,e,save,⟨stack,cap,fr⟩,blocks⟩ _
  obtain ⟨m,l,r,shape⟩ := split_shape 3
  have exits := driver u (ys.map Prod.fst) m _ l r shape stack
  have run := (top_run hc pc x h y e shape exits).map
    (fun p => (TreeOut.mk p,ys.map Prod.snd))
  rw [map_eq_bind_pure_comp] at run
  refine run.conseq le_rfl ?_
  rintro t z c ⟨p,⟨⟨picked,mem⟩,fit,count,cyc⟩,rfl⟩ _
  refine ⟨picked,fit,save.keep ?_,?_,Nat.add_le_add blocks count,
    (Nat.add_le_add cap cyc).trans (le_max_left _ _)⟩
  · intro a lo hi
    apply mem
    change a.toNat < 0x6fe5d0 at hi
    simp [searchFrame]; omega
  · intro a out
    rw [mem a (fun r hr => out r (List.mem_append_right _ hr))]
    exact fr a (fun r hr => out r (List.mem_append_left _ hr))

end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Lower

namespace ShrincsGolfCandidate.S2769.Machine.Sr.TopE.Select
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open Packed UO UO.Retry.Twins
open Packed.Setup (d3)
set_option maxHeartbeats 900000
set_option maxRecDepth 8000

variable {im : Image} {base stop : Word} {s u : MachineState} {m n : Nat} {l r : Tr}
  {ys : List (List Node)} {v a : MachineState} {fill : Word} {h : HalfP} {sp : Word}

structure RoutedS (start : Word) (u a : MachineState) (h : HalfP) : Prop where
  pc : a.pc = start
  regs : RegsPreserved [.x6,.x24,.x25] u a
  mem : ∀ p, a.getMem p = u.getMem p
  indices : match h.q with
    | [] => a.getReg .x24 = 0 ∧ a.getReg .x25 = 0
    | p::_ => a.getReg .x24 = BitVec.ofNat 64 (p.1+1) ∧ a.getReg .x25 = BitVec.ofNat 64 (p.2+1)

theorem beforeS (entered : Setup.Entered s v 0 ys) (ready : Top.LazyReady fill d3 ys m n l r v u h)
    (route : RoutedS base u a h) : MemEqOutside writes s a ∧ a.getReg .x2 = s.getReg .x2 := by
  refine ⟨?_,(route.regs _ (by decide)).trans (ready.stack.trans entered.sp)⟩
  intro p out
  have old := entered.mem.trans ready.mem
  exact (route.mem p).trans (old p (by simp [writes,Setup.ranges] at out ⊢; omega))

theorem lazy_runS (hc : Installed im base stop) (shape : htShape 3 = .join m n l r)
    (entered : Setup.Entered s v 0 ys) (ready : Top.LazyReady fill d3 ys m n l r v u h)
    (route : RoutedS base u a h) (stack : s.getReg .x2 = sp) :
    ∃ t k, Steps im a k k t ∧ k ≤ fee true l r + 2 ∧ result base stop sp s u t h := by
  obtain ⟨prior,sa⟩ := beforeS entered ready route
  obtain ⟨w,j,small,go,sw,mw,pw⟩ := start hc.toLink route.pc
  have kept : Keep d3.top true u w := Keep.same (fun p => (mw p).trans (route.mem p))
  have spw := sw.trans (sa.trans stack)
  have old : MemEqOutside writes s w := fun p hp => (mw p).trans (prior p hp)
  have idx := route.indices
  unfold result
  cases eq : h.q with
  | nil =>
    rw [eq] at idx
    rw [if_pos idx.1] at pw
    obtain ⟨t,run,pt,st,mt⟩ := enter_batch hc pw
    exact ⟨t,_,go.trans run,by simp [fee]; omega,pt,st.trans spw,
      fun p hp => (mt p).trans (old p hp),kept.trans (Keep.same mt)⟩
  | cons p q =>
    rw [eq] at idx
    have valid : d3.top.Valid := Setup.plan_valid 3 0
    have rows : Rows d3.top u ys (.join m n l r) 1 9 0 := shape ▸ ready.rows.1
    obtain ⟨_,_,_,_,_,_,_,rl,rr⟩ := rows
    have sl := lazy_source valid ready.rows rl ready.tree.2.2.2.2.1 ready.evenL (by decide)
    have sr := lazy_source valid ready.rows rr ready.tree.2.2.2.2.2 ready.evenR (by decide)
    obtain ⟨x,y⟩ := ready.pairs p (by rw [eq]; exact List.mem_cons_self)
    have cap := (Z.Even.capZ ready.evenL).trans (rooms shape).1.cap
    have ne : a.getReg .x24 ≠ 0 := by
      rw [idx.1,ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,show (0 : Word).toNat = 0 from rfl]; omega
    rw [if_neg ne] at pw
    obtain ⟨pt,flag,xl,yr⟩ := pw
    obtain ⟨t,k,bill,run,st,mem,out⟩ := select hc shape ready.goodL ready.goodR sl sr x y
      pt (xl.trans idx.1) (yr.trans idx.2) flag kept
    refine ⟨t,_,go.trans run,by omega,?_⟩
    have final := old.trans (widen mem)
    simp only [Bool.true_and] at out
    simp only
    split at out <;> rename_i cond
    · rw [if_pos cond]; exact ⟨out.1,st.trans spw,final,out.2⟩
    · rw [if_neg cond]
      rw [spw] at out
      exact ⟨out,final⟩

theorem child_room8 (shape : htShape 3 = .join m n l r)
    (el : Even l h.l) (er : Even r h.r) :
    allowance l h.l + allowance r h.r + Top.rootCost l r + 50004 +
      fee true l r + 8 + 192*(tot h.l + tot h.r) ≤ topBudget := by
  have le (t : Tr) : SFit.sortTree false t ≤ SFit.sortTree true t := by
    induction t <;> simp only [SFit.sortTree,SFit.sortNode,Bool.false_eq_true,if_false,if_true] <;> omega
  have eq := Wk.sum_tab (k := 3) (by decide)
  change (130+512+14*32)*(htShape 3).hard + SFit.sortBelow true (htShape 3) + 8000000 +
    2000000 = 190510096 at eq
  have hard := room3.1
  rw [shape,SFit.sortBelow] at eq
  rw [shape] at hard
  change l.hardAt+r.hardAt = 111744 at hard
  rw [show (Tr.join m n l r).hard = 111744 from hard] at eq
  have := Top.tot_hard el
  have := Top.tot_hard er
  have := le l
  have := le r
  have := (rooms shape).1.cap
  have := (rooms shape).2.1.cap
  simp only [allowance,Top.rootCost,fee,if_true,topBudget]
  omega

def ChildrenS (im : Image) (base sp : Word) : Prop :=
  ∀ {s v u w : MachineState} {ys : List (List Node)} {m n : Nat} {l r : Tr} {fill : Word} {h : HalfP},
    htShape 3 = .join m n l r → Setup.Entered s v 0 ys → Top.LazyReady fill d3 ys m n l r v u h →
    (h.q = [] ∨ (h.l.twins || h.r.twins) = true) → Restart base sp s u w →
    ∃ (wl wr start : Nat) (left : MachineState → Top.Child → Prop),
      wl+wr+Top.rootCost l r+50004 + fee true l r + 8 + 192*(tot h.l+tot h.r) ≤ topBudget ∧
      (Amt im w (batchP (htCtx 3 0 ys) l 8 0 h.l) wl fun t a _ calls =>
        left t a ∧ calls + tot h.l ≤ l.hardAt) ∧
      ∀ t a, left t a → Wf l a.1 → (∀ j ∈ a.2.2, j < a.1.es.length) → a.2.2.length ≤ l.cap →
        Amt im t (batchP (htCtx 3 0 ys) r 8 1 h.r) wr fun z b _ calls =>
          PairData sp s z l r a.1 b.1 ∧
          Top.RootInputAt (base+504) d3 m start a.1 b.1 a.2.2 b.2.2 z ∧
          calls + tot h.r ≤ r.hardAt

theorem Runs.childrenS {entry : Word} (runs : Runs im base entry sp)
    (jump : ∀ w : MachineState, w.pc = base+800 →
      ∃ k, Steps im w k k (w.setPC entry) ∧ k ≤ 1) : ChildrenS im base sp := by
  intro s v u w ys m n l r fill h shape _ ready _ restart
  obtain ⟨k,go,small⟩ := jump w restart.pc
  have moved : Restart (entry-800) sp s u (w.setPC entry) :=
    ⟨by rw [BitVec.sub_add_cancel]; rfl,restart.stack,restart.mem,
      restart.data.trans (Keep.same (fun _ => rfl))⟩
  obtain ⟨desc,rl,rr⟩ := moved.read shape ready
  obtain ⟨start,left,first,second⟩ := runs (ys := ys) (w := w.setPC entry) shape rfl restart.stack
    desc ready.evenL ready.evenR ready.goodL ready.goodR ready.pdL ready.pdR rl rr
  refine ⟨allowance l h.l,allowance r h.r,start,left,
    child_room8 shape ready.evenL ready.evenR,?_,?_⟩
  · have := Top.tot_hard ready.evenL
    exact (Amt.steps (k1 := 1) go small small first).mono (by unfold allowance; omega)
      (fun _ _ _ _ _ res => res)
  · intro t A ls wf valid size
    refine (second t A ls wf valid size).mono le_rfl ?_
    rintro z B _ _ _ ⟨saved,args,bill⟩
    exact ⟨⟨saved.stack,moved.mem.trans saved.mem,saved.left,saved.right,saved.next⟩,args,bill⟩

theorem signer_childrenS (jump : CodeAt im 0x37a8 [0x2240006f#32])
    (runs : Runs im 0x3488 0x39cc sp) : ChildrenS im 0x3488 sp := by
  apply runs.childrenS
  intro w pc
  change w.pc = 0x37a8 at pc
  have read : ShrincsGolf.Riscv.fetch im w = some (.base (.JAL .x0 548#21)) :=
    (CodeAt.fetch_at jump 0 _ rfl w (by simpa using pc)).trans rfl
  have go : ordinaryStep w (.base (.JAL .x0 548#21)) = some (w.setPC 0x39cc) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,pc]
    rfl
  exact ⟨1,Steps.step read go (Steps.refl _),le_rfl⟩


structure ExitsS (im : Image) : Prop where
  missJ : CodeAt im 0x3478 [0xdf1fe06f#32]
  acceptJ : CodeAt im 0x3480 [0xdfdfe06f#32]
  miss : CodeAt im 0x2268 UO.Retry.missCode
  accept : CodeAt im 0x227c UO.Retry.acceptCode

theorem routeS (ex : ExitsS im) (entered : Setup.Entered s v 0 ys)
    (ready : Top.LazyReady 0x3238 d3 ys m n l r v u h) (stack : s.getReg .x2 = 0xfa0000#64) :
    ∃ a k, Steps im u k k a ∧ k ≤ 6 ∧ (h.q ≠ [] → k ≤ 4) ∧ RoutedS 0x3488 u a h := by
  have sp : u.getReg .x2 = 0xfa0000#64 := ready.stack.trans (entered.sp.trans stack)
  have ex' := ready.exit
  revert ex'
  cases eq : h.q with
  | nil =>
    intro ex'
    obtain ⟨a,run,pa,x24,x25,rg,mm⟩ := UO.Retry.miss_top ex.missJ ex.miss (by rw [ex']; rfl) sp
    refine ⟨a,6,run,le_rfl,fun ne => absurd rfl ne,⟨pa,rg.trans (RegsPreserved.refl [] _)
      (by decide) (by decide),mm,?_⟩⟩
    rw [eq]
    exact ⟨x24,x25⟩
  | cons p q =>
    intro ex'
    obtain ⟨a,run,pa,rg,mm⟩ := UO.Retry.accept_top ex.acceptJ ex.accept (by rw [ex'.1]; rfl) sp
    refine ⟨a,4,run,by decide,fun _ => le_rfl,⟨pa,rg.trans (RegsPreserved.refl [] _)
      (by decide) (by decide),mm,?_⟩⟩
    rw [eq]
    exact ⟨(rg .x24 (by decide)).trans ex'.2.1,(rg .x25 (by decide)).trans ex'.2.2⟩

theorem handlersS (hc : Installed im 0x3488 0x3484) (ex : ExitsS im)
    (children : ChildrenS im 0x3488 0xfa0000#64) (shape : htShape 3 = .join m n l r)
    (stack : s.getReg .x2 = 0xfa0000#64) :
    Handlers im 0x3238 s 0 ys m n l r
      (fun t z => Picked 0x3484 0xfa0000#64 t z ∧ MemEqOutside writes s t) := by
  constructor
  · intro v u h p q entered ready eq ok
    obtain ⟨a,k0,run0,_,small,route⟩ := routeS ex entered ready stack
    have k4 := small (by rw [eq]; exact List.cons_ne_nil _ _)
    obtain ⟨t,k,run,price,res⟩ := lazy_runS hc shape entered ready route stack
    have := fee_room shape ready.evenL ready.evenR
    simp only [result,eq,ok,Bool.false_eq_true,if_false] at res
    exact ⟨t,k0+k,k0+k,run0.trans run,by omega,res⟩
  · intro v u h entered ready why
    obtain ⟨a,k0,run0,k6,_,route⟩ := routeS ex entered ready stack
    obtain ⟨w,k,run,price,res⟩ := lazy_runS hc shape entered ready route stack
    have restart : Restart 0x3488 0xfa0000#64 s u w := by
      rcases why with empty | twins
      · simpa only [result,empty] using res
      · unfold result at res
        cases eq : h.q <;> simp only [eq,twins,if_true] at res <;> exact res
    obtain ⟨wl,wr,start,left,cost,lrun,rrun⟩ := children shape entered ready why restart
    have go := Top.batchRun hc.root (d := d3) (start := start) (m := m) (pick := 50004)
      (wl := wl) (wr := wr) (h := h) (htCtx 3 0 ys) (fun _ _ _ => rfl) ready.goodL ready.goodR
      left (fun z a b => PairData 0xfa0000#64 s z l r a.1 b.1)
      (fun t z => Picked 0x3484 0xfa0000#64 t z ∧ MemEqOutside writes s t)
      lrun rrun (fun _ _ _ _ => finish hc shape)
    exact (Amt.steps (k1 := k0+k) (run0.trans run) le_rfl le_rfl go).mono (by omega)
      (fun _ _ _ _ _ res => res)

end ShrincsGolfCandidate.S2769.Machine.Sr.TopE.Select
