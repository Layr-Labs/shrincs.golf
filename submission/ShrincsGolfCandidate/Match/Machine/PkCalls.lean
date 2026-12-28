-- Modified 2026-12-22 (Yukon, HTV relink; ours)
-- Modified 2026-12-22 (Yukon, B44: verifier fail-exit, gate and hash-stub peepholes on 14bfdedf (jackylee0424), relinked; ours)
-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
-- Modified 2026-12-20 (Yukon, EV: the verifier's fold-table generator drops its final zero store and pointer step, the pointer step moving into the packed-key routine's spare word before the second call; idea: ty-perbole, submission e4c66d28): verify 9,032 -> 9,024 B, VF_OWN -3
-- Modified 2026-12-19 (Yukon, C16: the suffix decoder's unrolled digit scripts become a 64-byte op table read by a 17-word interpreter, with an 8-word entry stub copying the table to 0xfc0; idea: RKursatV, submission 979dcf0d (change 16)): verify 9,312 -> 9,032 B, VF_OWN +355
-- Modified 2026-12-19 (Yukon, C15: one field loop serves the unpacker's 133 chain fields, top quotient and four carried quotients, and the code behind it moves down 61 words; idea: RKursatV, submission 979dcf0d (change 15)): verify 9,556 -> 9,312 B, VF_OWN +78
-- Modified 2026-12-19 (Yukon, TL: the verifier fold's ten unrolled tree-word stores become a 3-word loop and the fold tail and boot code shift up 7 words; idea: RKursatV, submission 0ba8e4cd): verify 9,584 -> 9,556 B, VF_OWN +80
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-19 (Yukon, CL-b: the fold's 26 freed words are cashed, the code behind them moves up 0x68 bytes; idea: RKursatV, submission 0ba8e4cd): the two table-generator calls re-encoded
-- Modified 2026-12-19 (Yukon, F10 cash: the fold-table generator moves into the fold's free words at 0x2cf4; idea: RKursatV, submission 0ba8e4cd)
-- Modified 2026-12-19 (Yukon, #8 cash 2: the tail unpacker's last block and the handoff jump move into the packed root's free words at 0x21e0 behind `j 0x21e0`; idea: RKursatV, submission 0ba8e4cd): `surviveCode` words 11 and 14
-- Modified 2026-12-19 (Yukon, #8 cash: the tail unpacker's 12-word spread/fill block moves into the merge routine's free words at 0x1fc4 and the boot block behind it moves up 12 words; idea: RKursatV, submission 0ba8e4cd): `surviveCode` words 11 and 14 (the generator calls)
-- Modified 2026-12-19 (Yukon, #8: the merge routine's three 192-bit adds share one copy and the packed root's two hash frames become a 2-turn loop, leaving holes at 0x1fc4 and 0x21e0; idea: RKursatV, submission 0ba8e4cd): `loopCode` and `run_survive_loop` (2-turn hash loop, 89 steps / 111 cycles); `Tail47At`
-- Modified 2026-12-18 (Yukon, V-t: the verifier's fold tables from 36 descriptor bytes (idea: kasimir47, submission 6439128f; RKursatV's table generator, PR 998, submission 61aa268a)): the packed-key routine's dead words 8..16 hold the generator glue (0x20d4).
-- Modified 2026-12-18 (Yukon, V14: start-up prepare words in ht_verify's dead words; RKursatV, submission b9562a43): a jump re-encoded for the start-up code that moved down 6 words.
-- Modified 2026-12-18 (Yukon, V12: start-up fold body in the packed-key routine's dead words; RKursatV, submission b9562a43): the verifier's packed-key routine holds the start-up fold body and exit in its dead words 8..16.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.PkWords
import ShrincsGolfCandidate.Match.Machine.Hash

section E1PkFold

namespace ShrincsGolfCandidate.S2769.Machine.Pk
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

theorem carry_eq (a b : Word) :
    (a+b).toNat + 2^64 * (carry a b).toNat = a.toNat + b.toNat ∧ (carry a b).toNat ≤ 1 := by
  simp only [carry, bv_ult_eq, decide_eq_true_eq, BitVec.toNat_add]
  have := a.isLt
  have := b.isLt
  split_ifs <;> simp only [BitVec.reduceToNat] <;> omega

theorem sum_halves (z : BitVec 256) :
    let a := z.extractLsb' 0 64
    let b := z.extractLsb' 64 64
    let c := z.extractLsb' 128 64
    let d := z.extractLsb' 192 64
    let l := a + c
    let h := b + d + carry a c
    let k := carry b d + carry (b+d) (carry a c)
    l.toNat + 2^64 * h.toNat + 2^128 * k.toNat = z.toNat % 2^128 + z.toNat / 2^128 := by
  intro a b c d l h k
  have splitZ : a.toNat + 2^64*b.toNat + (c.toNat + 2^64*d.toNat) =
      z.toNat % 2^128 + z.toNat / 2^128 := by
    have := z.isLt
    simp only [a,b,c,d,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
    omega
  have A := carry_eq a c
  have B := carry_eq b d
  have C := carry_eq (b+d) (carry a c)
  dsimp only [l,h,k]
  rw [BitVec.toNat_add (carry b d), Nat.mod_eq_of_lt (by omega)]
  omega

theorem mul5_eq (a : Word) :
    (a*5#64).toNat + 2^64*(rv64_mulhu a 5#64).toNat = a.toNat * 5 ∧
    (rv64_mulhu a 5#64).toNat ≤ 4 := by
  rw [BitVec.toNat_mul, rv64_mulhu_toNat]
  have := a.isLt
  simp only [BitVec.reduceToNat]
  omega

theorem mul_halves (a b k : Word) (n : Nat)
    (hs : a.toNat + 2^64*b.toNat + 2^128*k.toNat = n) (hn : n < 2 * 2^128) :
    let l := a * 5#64
    let h := b * 5#64 + rv64_mulhu a 5#64
    let t := k * 5#64 + rv64_mulhu b 5#64 + carry (b*5#64) (rv64_mulhu a 5#64)
    l.toNat + 2^64*h.toNat + 2^128*t.toNat = 5*n := by
  intro l h t
  have A := mul5_eq a
  have B := mul5_eq b
  have C := carry_eq (b*5#64) (rv64_mulhu a 5#64)
  dsimp only [l,h,t]
  have K : (k*5#64).toNat = k.toNat * 5 := by
    rw [BitVec.toNat_mul, show (5#64).toNat = 5 by rfl, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add (_ + rv64_mulhu b 5#64), BitVec.toNat_add (k*5#64), K,
    Nat.mod_eq_of_lt (a := k.toNat * 5 + _) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem end_carry (a b k : Word) (n : Nat)
    (hs : a.toNat + 2^64*b.toNat + 2^128*k.toNat = n) (hn : n < 10 * 2^128) :
    let l := a + k + carry b (carry a k)
    let h := b + carry a k
    let t := n % 2^128 + n / 2^128
    l.toNat + 2^64*h.toNat = t % 2^128 + t / 2^128 := by
  intro l h t
  have A := carry_eq a k
  have B := carry_eq b (carry a k)
  have := a.isLt
  have := b.isLt
  have hL := (a+k).isLt
  have hH := (b+carry a k).isLt
  have h1 : t = a.toNat + 2^64*b.toNat + k.toNat := by
    dsimp [t]
    have eq : n / 2^128 = k.toNat := by omega
    omega
  have h2 : t / 2^128 = (carry b (carry a k)).toNat := by omega
  dsimp only [l,h]
  rw [BitVec.toNat_add (a+k), Nat.mod_eq_of_lt (by omega)]
  omega

theorem test_max (a b : Word) :
    ((a &&& b) + 1#64 = 0#64) ↔ a.toNat + 2^64*b.toNat = 2^128-1 := by
  have e (x : Word) : x + 1#64 = 0#64 ↔ x = BitVec.allOnes 64 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_add, ← BitVec.toNat_inj (x := x)]
    have := x.isLt
    simp only [BitVec.toNat_allOnes, BitVec.reduceToNat]
    omega
  rw [e, BitVec.and_eq_allOnes_iff]
  have := a.isLt
  have := b.isLt
  simp only [← BitVec.toNat_inj, BitVec.toNat_allOnes]
  omega

theorem canonical (a b : Word) (z : BitVec 256)
    (hs : let n := 5 * (z.toNat % 2^128 + z.toNat / 2^128)
          let t := n % 2^128 + n / 2^128
          a.toNat + 2^64*b.toNat = t % 2^128 + t / 2^128) :
    if (a &&& b) + 1#64 = 0#64 then rootFold z.toNat = 0
    else a.toNat + 2^64*b.toNat = rootFold z.toNat := by
  simp only [test_max, rootFold] at *
  have := z.isLt
  split_ifs <;> omega

theorem pack_last (p : Node × Node) (z : BitVec 256) (a b : Word)
    (hab : a.toNat + 2^64*b.toNat = rootFold z.toNat) :
    let c := BitVec.ofNat 64 (pkSumOf p.1 p.2)
    a + c = (pkRootOf p z).extractLsb' 0 64 ∧
    b + carry a c = (pkRootOf p z).extractLsb' 64 64 := by
  intro c
  have hc : c.toNat = pkSumOf p.1 p.2 :=
    bv_ofNat_toNat_of_lt ((pkSumOf_lt ..).trans (by decide))
  have hp : (pkRootOf p z).toNat = c.toNat + rootFold z.toNat := by
    rw [hc, rootFold_eq _ z.isLt, pkRootOf, pkPack_toNat,
      Nat.mod_eq_of_lt (pkSumOf_lt ..), Nat.mod_eq_of_lt (pkHashOf_lt _)]
    rfl
  have C := carry_eq a c
  have := (a+c).isLt
  have := (pkRootOf p z).isLt
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  · omega
  · rw [BitVec.toNat_add]; omega

end ShrincsGolfCandidate.S2769.Machine.Pk

end E1PkFold

section E1PkPack

namespace ShrincsGolfCandidate.S2769.Machine.Pk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

abbrev pc (base : Word) (i : Nat) := base + BitVec.ofNat 64 (4*i)
def part (i n : Nat) := (CODE_pk_chain.drop i).take n

variable {im : Image} {base : Word}

private theorem straightAt {r : Result} {i n : Nat}
    (hc : CodeAt im (pc base i) (part i n))
    (hr : symRun ⟨true⟩ (part i n) 0x1000#64 60 = some r)
    (hi : allPcIndep (part i n) = true)
    (s : MachineState) (hp : s.pc = pc base i) (ho : r.obligs s)
    (he : r.pc.eval s = 0x1000#64 + BitVec.ofNat 64 (4*n)) :
    Steps im s r.steps r.cycles (r.st.toState s (pc base (i+n))) := by
  have h := symRun_reloc hr hi hc s hp ho
  rw [he, bv_reloc_pc0] at h
  unfold pc at *
  rw [BitVec.add_assoc, bv_ofNat_add, ← Nat.mul_add] at h
  exact h

theorem straight {r : Result} {i n : Nat}
    (hc : CodeAt im base CODE_pk_chain)
    (hr : symRun ⟨true⟩ (part i n) 0x1000#64 60 = some r)
    (hi : allPcIndep (part i n) = true) (hle : i+n ≤ 82)
    (s : MachineState) (hp : s.pc = pc base i) (ho : r.obligs s)
    (he : r.pc.eval s = 0x1000#64 + BitVec.ofNat 64 (4*n)) :
    Steps im s r.steps r.cycles (r.st.toState s (pc base (i+n))) :=
  straightAt (CodeAt.sub hc i n hle) hr hi s hp ho he

private abbrev TailAt (im : Image) (base : Word) :=
  CodeAt im (pc base 18) (CODE_pk_chain.drop 18)

private theorem TailAt.part (hc : TailAt im base) (i n : Nat)
    (lo : 18 ≤ i) (hi : i+n ≤ 82) : CodeAt im (pc base i) (part i n) := by
  have h := CodeAt.sub hc (i-18) n (by change i-18+n ≤ 64; omega)
  rw [List.drop_drop, show 18+(i-18) = i by omega] at h
  have addr : pc base 18 + BitVec.ofNat 64 (4*(i-18)) = pc base i := by
    unfold pc
    rw [BitVec.add_assoc, bv_ofNat_add]
    congr 2
    omega
  rwa [addr] at h

private theorem legacyTail (hc : CodeAt im base CODE_pk_chain) : TailAt im base :=
  CodeAt.sub hc 18 64 (by decide)

/-- Yukon #8: the pack tail alone (the key generator's words 47..81), so the verifier's loop version can place
it at its own offset. -/
private abbrev Tail47At (im : Image) (base : Word) :=
  CodeAt im (pc base 47) (CODE_pk_chain.drop 47)

private theorem Tail47At.part (hc : Tail47At im base) (i n : Nat)
    (lo : 47 ≤ i) (hi : i+n ≤ 82) : CodeAt im (pc base i) (part i n) := by
  have h := CodeAt.sub hc (i-47) n (by change i-47+n ≤ 35; omega)
  rw [List.drop_drop, show 47+(i-47) = i by omega] at h
  have addr : pc base 47 + BitVec.ofNat 64 (4*(i-47)) = pc base i := by
    unfold pc
    rw [BitVec.add_assoc, bv_ofNat_add]
    congr 2
    omega
  rwa [addr] at h

private theorem TailAt.t47 (hc : TailAt im base) : Tail47At im base := by
  have h := hc.part 47 35 (by decide) (by decide)
  rwa [show Pk.part 47 35 = CODE_pk_chain.drop 47 by decide] at h

theorem outside {st : SymState} (s : MachineState) (p : Word)
    (h : ∀ kv ∈ st.mem, 4096 ≤ (kv.1.eval s).toNat ∧ (kv.1.eval s).toNat < 4192) :
    MemEqOutside hashBufRange s (st.toState s p) := by
  refine SymState.memEqOutside s p fun kv hm a ha e => ?_
  have h1 := ha (4096,4192) (by simp [hashBufRange])
  have h2 := h kv hm
  rw [e] at h1
  omega

shrincs_block p47 := symRun ⟨true⟩ (part 47 11) 0x1000#64 60
shrincs_block p58 := symRun ⟨true⟩ (part 58 9) 0x1000#64 60
shrincs_block p67 := symRun ⟨true⟩ (part 67 5) 0x1000#64 60
shrincs_block p72 := symRun ⟨true⟩ (part 72 3) 0x1000#64 60
shrincs_block p75 := symRun ⟨true⟩ (part 75 2) 0x1000#64 60
shrincs_block p77 := symRun ⟨true⟩ (part 77 5) 0x1000#64 60

abbrev regs : List Reg := [.x6,.x7,.x13,.x14,.x15,.x16,.x17]
abbrev triple (s : MachineState) : Nat :=
  (s.getReg .x13).toNat + 2^64*(s.getReg .x14).toNat + 2^128*(s.getReg .x15).toNat
abbrev pair (s : MachineState) : Nat := (s.getReg .x13).toNat + 2^64*(s.getReg .x14).toNat

private theorem foldTail (hc : Tail47At im base) (s : MachineState) (z : BitVec 256)
    (hp : s.pc = pc base 47) (h12 : s.getReg .x12 = ADDR_HOUT)
    (h21 : s.getReg .x21 = 5#64) (ho : HoutAt s z) :
    ∃ t n, n ≤ 30 ∧ Steps im s n (n+15) t ∧ t.pc = pc base 77 ∧ pair t = rootFold z.toNat ∧
      RegsPreserved regs s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have idr : ∀ r ∈ regs, r ∈ regs := fun _ h => h
  have st := straightAt (hc.part 47 _ (by decide) (by decide)) p47 rfl s hp (by
    simp only [Result.obligs, p47.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h12]; decide) rfl
  let u := p47.res.st.toState s (pc base 58)
  have ru : RegsPreserved regs s u := SymState.regsPreserved rfl s _
  have mu : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have su : Steps im s 11 11 u := st
  have pu : u.pc = pc base 58 := rfl
  have hu : triple u = z.toNat % 2^128 + z.toNat / 2^128 := by
    have e0 : s.getMem ADDR_HOUT = z.extractLsb' 0 64 := ho 0 (by decide)
    have e1 : s.getMem (ADDR_HOUT + 8#64) = z.extractLsb' 64 64 := ho 1 (by decide)
    have e2 : s.getMem (ADDR_HOUT + 16#64) = z.extractLsb' 128 64 := ho 2 (by decide)
    have e3 : s.getMem (ADDR_HOUT + 24#64) = z.extractLsb' 192 64 := ho 3 (by decide)
    simp only [triple, u, SymState.toState_getReg, p47.res, RegFile.get, E.eval, BinOp.eval,
      h12, BitVec.add_zero, e0,e1,e2,e3]
    exact sum_halves z
  clear_value u
  have uv := straightAt (hc.part 58 _ (by decide) (by decide)) p58 rfl u pu trivial rfl
  let v := p58.res.st.toState u (pc base 67)
  have rv : RegsPreserved regs s v := ru.trans (SymState.regsPreserved (clob := regs) rfl u _) idr idr
  have mv : ∀ a, v.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u _ a).trans (mu a)
  have sv : Steps im s 20 35 v := su.trans uv
  have pv : v.pc = pc base 67 := rfl
  have hn := z.isLt
  have hv : triple v = 5 * (z.toNat % 2^128 + z.toNat / 2^128) := by
    have u21 := (ru .x21 (by decide)).trans h21
    simp only [triple, v, SymState.toState_getReg, p58.res, RegFile.get, E.eval, BinOp.eval, u21]
    exact mul_halves _ _ _ _ hu (by omega)
  clear_value v
  have vw := straightAt (hc.part 67 _ (by decide) (by decide)) p67 rfl v pv trivial rfl
  let w := p67.res.st.toState v (pc base 72)
  have rw' : RegsPreserved regs s w := rv.trans (SymState.regsPreserved (clob := regs) rfl v _) idr idr
  have mw : ∀ a, w.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl v _ a).trans (mv a)
  have sw : Steps im s 25 40 w := sv.trans vw
  have pw : w.pc = pc base 72 := rfl
  have hw := canonical (w.getReg .x13) (w.getReg .x14) z (by
    simp only [w, SymState.toState_getReg, p67.res, RegFile.get, E.eval, BinOp.eval]
    exact end_carry _ _ _ _ hv (by omega))
  clear_value w
  have wx := symRun_reloc p72 (by rfl) (hc.part 72 3 (by decide) (by decide)) w pw trivial
  generalize hx : p72.res.st.toState w _ = x at wx
  have rx : RegsPreserved regs s x := by rw [← hx]; exact rw'.trans (SymState.regsPreserved (clob := regs) rfl w _) idr idr
  have mx : ∀ a, x.getMem a = s.getMem a := by rw [← hx]; exact fun a => (SymState.memEq_of_nil rfl w _ a).trans (mw a)
  have px : x.pc = if (w.getReg .x13 &&& w.getReg .x14) + 1#64 = 0#64 then pc base 75 else pc base 77 := by
    rw [← hx]
    simp only [SymState.toState_pc, p72.res, E.eval, BinOp.eval, CmpOp.eval, bne_iff_ne]
    split_ifs <;> first | exact bv_reloc_off base _ _ _ rfl | contradiction
  split_ifs at px hw with he
  · have xy := straightAt (hc.part 75 _ (by decide) (by decide)) p75 rfl x px trivial rfl
    exact ⟨_,30,le_rfl,(sw.trans wx).trans xy,rfl,hw.symm,
      rx.trans (SymState.regsPreserved (clob := regs) rfl x _) idr idr,
      fun a => (SymState.memEq_of_nil rfl x _ a).trans (mx a)⟩
  · exact ⟨x,28,by decide,sw.trans wx,px, by rw [← hx]; exact hw,rx,mx⟩

theorem fold_run (hc : CodeAt im base CODE_pk_chain) (s : MachineState) (z : BitVec 256)
    (hp : s.pc = pc base 47) (h12 : s.getReg .x12 = ADDR_HOUT)
    (h21 : s.getReg .x21 = 5#64) (ho : HoutAt s z) :
    ∃ t n, n ≤ 30 ∧ Steps im s n (n+15) t ∧ t.pc = pc base 77 ∧ pair t = rootFold z.toNat ∧
      RegsPreserved regs s t ∧ ∀ a, t.getMem a = s.getMem a :=
  foldTail (legacyTail hc).t47 s z hp h12 h21 ho

private theorem packTail (hc : Tail47At im base) (s : MachineState) (p : Node × Node)
    (z : BitVec 256) (hp : s.pc = pc base 47) (h12 : s.getReg .x12 = ADDR_HOUT)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2))
    (h21 : s.getReg .x21 = 5#64) (ho : HoutAt s z) :
    ∃ t n, n ≤ 35 ∧ Steps im s n (n+15) t ∧ t.pc = pc base 82 ∧ t.getReg .x12 = ADDR_HOUT ∧
      PackedAt t (pkRootOf p z) ∧ RegsPreserved allClob s t ∧ MemEqOutside hashBufRange s t := by
  obtain ⟨u,n,hn,su,pu,hu,ru,mu⟩ := foldTail hc s z hp h12 h21 ho
  have u12 := (ru .x12 (by decide)).trans h12
  have u20 := (ru .x20 (by decide)).trans h20
  have uv := straightAt (hc.part 77 _ (by decide) (by decide)) p77 rfl u pu (by
    simp only [Result.obligs, p77.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u12]; decide) rfl
  have h := pack_last p z _ _ hu
  refine ⟨_,n+5,by omega, Steps.of_eq (su.trans uv) rfl (by simp only [p77.res]),rfl,u12,?_,
    ru.trans (SymState.regsPreserved (clob := regs) rfl u _) (by decide) (by decide), ?_⟩
  · unfold PackedAt
    simp only [SymState.toState_getMem, p77.res, memEval, Addr.eval, E.eval, BinOp.eval,
      u12, u20, ADDR_HOUT, BitVec.reduceAdd, BitVec.reduceEq, if_true, if_false]
    exact h
  · intro a ha
    have hv := outside (st := p77.res.st) u (pc base 82) (by
      simp only [p77.res, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, Addr.eval, E.eval, u12]; decide)
    exact (hv a ha).trans (mu a)

theorem pack_run (hc : CodeAt im base CODE_pk_chain) (s : MachineState) (p : Node × Node)
    (z : BitVec 256) (hp : s.pc = pc base 47) (h12 : s.getReg .x12 = ADDR_HOUT)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2))
    (h21 : s.getReg .x21 = 5#64) (ho : HoutAt s z) :
    ∃ t n, n ≤ 35 ∧ Steps im s n (n+15) t ∧ t.pc = pc base 82 ∧ t.getReg .x12 = ADDR_HOUT ∧
      PackedAt t (pkRootOf p z) ∧ RegsPreserved allClob s t ∧ MemEqOutside hashBufRange s t :=
  packTail (legacyTail hc).t47 s p z hp h12 h20 h21 ho

end ShrincsGolfCandidate.S2769.Machine.Pk

end E1PkPack

section E1PkCalls

namespace ShrincsGolfCandidate.S2769.Machine.Pk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

variable {im : Image} {base : Word}

open ShrincsGolfCandidate.S2795.Scheme (hQuery)

def header (j : Nat) := packHdr0 TAG_CIRCUIT (KIND_H_HT + KIND_REP) 3 0 8 j 0

structure Context (s : MachineState) (p : Node × Node) (j : Nat) : Prop where
  x5 : s.getReg .x5 = 0#64
  x6 : s.getReg .x6 = header j
  x10 : s.getReg .x10 = ADDR_HBUF
  x11 : s.getReg .x11 = 64#64
  x12 : s.getReg .x12 = ADDR_HOUT
  x20 : s.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2)
  x21 : s.getReg .x21 = 5#64
  m8 : s.getMem 0x1008#64 = 0#64
  m48 : s.getMem 0x1030#64 = 0#64
  m56 : s.getMem 0x1038#64 = 0#64

structure Payload (s : MachineState) (j : Nat) (z : BitVec 256) : Prop where
  m0 : s.getMem 0x1000#64 = header j
  m16 : s.getMem 0x1010#64 = z.extractLsb' 0 64
  m24 : s.getMem 0x1018#64 = z.extractLsb' 64 64
  m32 : s.getMem 0x1020#64 = z.extractLsb' 128 64
  m40 : s.getMem 0x1028#64 = z.extractLsb' 192 64

def Frame (s t : MachineState) := RegsPreserved allClob s t ∧ MemEqOutside hashBufRange s t
theorem Frame.trans {s t u : MachineState} (h : Frame s t) (k : Frame t u) : Frame s u :=
  ⟨h.1.trans k.1 (fun _ x => x) (fun _ x => x), h.2.trans k.2⟩

theorem call (s : MachineState) (p : Node × Node) (j : Nat) (z : BitVec 256)
    (hf : fetch im s = some (.base .ECALL)) (h : Context s p j) (v : Payload s j z) :
    SimRun im s (hQuery (wireHRep 3 0 0 8 j z)) 1 (fun t ans c =>
      t.pc = s.pc + 4#64 ∧ Context t p j ∧ HoutAt t ans ∧ Frame s t ∧ Cost c 0 1) := by
  have hv := hashArgumentsValid_of s ADDR_HBUF ADDR_HOUT 1 h.x10 h.x11 h.x12 le_rfl
    (by decide) (by decide) (by decide) (by decide)
  have he : hashInput s = wireHRep 3 0 0 8 j z := by
    unfold wireHRep wireRep
    apply hashInput_eq_mkQuery s ADDR_HBUF 1 le_rfl _ h.x10 h.x11 (by decide) (by decide)
    intro k hk
    interval_cases k
    exacts [v.m0,h.m8,v.m16,v.m24,v.m32,v.m40,h.m48,h.m56]
  refine (SimRun.of_hash hf h.x5 hv he).conseq le_rfl ?_
  rintro t ans c ⟨rfl,rfl⟩ _
  have mem (a : Word) (ha : a.toNat < 4160 ∨ 4192 ≤ a.toNat) :
      (writeHash s ans).getMem a = s.getMem a := by
    apply writeHash_getMem_ne <;> rw [h.x12] <;> intro e <;> rw [e] at ha <;>
      simp [ADDR_HOUT] at ha
  have hm := writeHash_getMem_words s ans
  rw [h.x12] at hm
  refine ⟨rfl,⟨h.x5,h.x6,h.x10,h.x11,h.x12,h.x20,h.x21,(mem _ (by decide)).trans h.m8,
    (mem _ (by decide)).trans h.m48,(mem _ (by decide)).trans h.m56⟩,?_,
    ⟨writeHash_regsPreserved _ _ _,fun a ha => mem a (by
      have := ha (4096,4192) (by simp [hashBufRange]); omega)⟩,?_,le_rfl⟩
  · intro i hi
    interval_cases i
    exacts [hm.1,hm.2.1,hm.2.2.1,hm.2.2.2]
  · exact le_rfl

shrincs_block p0 := symRun ⟨true⟩ (part 0 33) 0x1000#64 60
shrincs_block p34 := symRun ⟨true⟩ (part 34 12) 0x1000#64 60

theorem first (hc : CodeAt im base CODE_pk_chain) (s : MachineState) (p : Node × Node)
    (z : BitVec 256) (hp : s.pc = pc base 0) (hi : RootInput s p)
    (ha : nodeHiBit p.1 = 0) (hb : nodeHiBit p.2 = 0) (ho : HoutAt s z) :
    SimRun im s (hQuery (wireHRep 3 0 0 8 0 z)) 34 (fun t ans c =>
      t.pc = pc base 34 ∧ Context t p 0 ∧ HoutAt t ans ∧ Frame s t ∧ Cost c 42 1) := by
  have su := straight hc p0 rfl (by decide) s hp (by simp [Result.obligs,p0.res,Oblig.all]) rfl
  let u := p0.res.st.toState s (pc base 33)
  have f : Frame s u := ⟨SymState.regsPreserved rfl s _, outside s _ (by
    simp [p0.res,Addr.eval,E.eval])⟩
  have hu : Context u p 0 := by
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl⟩
    simp only [u,SymState.toState_getReg,p0.res,RegFile.get,E.eval,BinOp.eval,
      BitVec.reduceToNat,Nat.reduceMod,hi.1,hi.2.1,hi.2.2.1,hi.2.2.2]
    exact residue_sum _ _ ha hb
  have v : Payload u 0 z := ⟨rfl,ho 0 (by decide),ho 1 (by decide),ho 2 (by decide),ho 3 (by decide)⟩
  have hf : fetch im u = some (.base .ECALL) :=
    (CodeAt.fetch_at hc 33 0x00000073#32 rfl u rfl).trans decode_ecall
  have hsu : Steps im s 33 42 u := su
  refine (SimRun.steps_then hsu (call u p 0 z hf hu v)).conseq le_rfl ?_
  rintro t a c ⟨c', ⟨ht, htc, hto, ft, ct⟩, _, rfl⟩ _
  refine ⟨ht.trans (by change pc base 33 + _ = _; unfold pc; rw [BitVec.add_assoc]; rfl),
    htc, hto, f.trans ft, ?_⟩
  simp only [Cost, ExecCost.add, Nat.zero_add] at ct ⊢
  omega

private theorem secondTail (hc : TailAt im base) (s : MachineState) (p : Node × Node)
    (z : BitVec 256) (hp : s.pc = pc base 34) (h : Context s p 0) (ho : HoutAt s z) :
    SimRun im s (hQuery (wireHRep 3 0 0 8 1 z)) 13 (fun t ans c =>
      t.pc = pc base 47 ∧ Context t p 1 ∧ HoutAt t ans ∧ Frame s t ∧ Cost c 12 1) := by
  have su := straightAt (hc.part 34 _ (by decide) (by decide)) p34 rfl s hp (by
    simp [Result.obligs,p34.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.x10,h.x12,ADDR_HBUF,ADDR_HOUT]
    <;> decide) rfl
  let u := p34.res.st.toState s (pc base 46)
  have f : Frame s u := ⟨SymState.regsPreserved rfl s _, outside s _ (by
    simp [p34.res,Addr.eval,E.eval,h.x10,ADDR_HBUF])⟩
  have hu : Context u p 1 := by
    refine ⟨h.x5,?_,h.x10,h.x11,h.x12,h.x20,h.x21,?_,?_,?_⟩
    · simp only [u,SymState.toState_getReg,p34.res,RegFile.get,E.eval,BinOp.eval,h.x6]; rfl
    all_goals simp [u,SymState.toState_getMem,p34.res,memEval,Addr.eval,E.eval,h.x10,ADDR_HBUF,h.m8,h.m48,h.m56]
  have v : Payload u 1 z := by
    have a : s.getMem 4160#64 = z.extractLsb' 0 64 := ho 0 (by decide)
    have b : s.getMem 4168#64 = z.extractLsb' 64 64 := ho 1 (by decide)
    have c : s.getMem 4176#64 = z.extractLsb' 128 64 := ho 2 (by decide)
    have d : s.getMem 4184#64 = z.extractLsb' 192 64 := ho 3 (by decide)
    constructor <;> simp [u,SymState.toState_getMem,p34.res,memEval,Addr.eval,E.eval,BinOp.eval,
      h.x10,h.x12,h.x6,ADDR_HBUF,ADDR_HOUT,a,b,c,d] <;> rfl
  have hf : fetch im u = some (.base .ECALL) :=
    (CodeAt.fetch_at hc 28 0x00000073#32 rfl u (by
      change pc base 46 = pc base 18 + _
      unfold pc
      rw [BitVec.add_assoc]
      rfl)).trans decode_ecall
  have hsu : Steps im s 12 12 u := su
  refine (SimRun.steps_then hsu (call u p 1 z hf hu v)).conseq le_rfl ?_
  rintro t a c ⟨c', ⟨ht, htc, hto, ft, ct⟩, _, rfl⟩ _
  refine ⟨ht.trans (by change pc base 46 + _ = _; unfold pc; rw [BitVec.add_assoc]; rfl),
    htc, hto, f.trans ft, ?_⟩
  simp only [Cost, ExecCost.add, Nat.zero_add] at ct ⊢
  omega

theorem second (hc : CodeAt im base CODE_pk_chain) (s : MachineState) (p : Node × Node)
    (z : BitVec 256) (hp : s.pc = pc base 34) (h : Context s p 0) (ho : HoutAt s z) :
    SimRun im s (hQuery (wireHRep 3 0 0 8 1 z)) 13 (fun t ans c =>
      t.pc = pc base 47 ∧ Context t p 1 ∧ HoutAt t ans ∧ Frame s t ∧ Cost c 12 1) :=
  secondTail (legacyTail hc) s p z hp h ho

def repeats (p : Node × Node) (a : BitVec 256) : OracleComp HashSpec PublicKey := do
  let b ← hQuery (wireHRep 3 0 0 8 0 a)
  let c ← hQuery (wireHRep 3 0 0 8 1 b)
  pure (pkRootOf p c)

private theorem runFromFirst (hc : TailAt im base) (s : MachineState) (p : Node × Node)
    (a : BitVec 256) (initial :
      SimRun im s (hQuery (wireHRep 3 0 0 8 0 a)) 34 (fun t ans c =>
        t.pc = pc base 34 ∧ Context t p 0 ∧ HoutAt t ans ∧ Frame s t ∧ Cost c 42 1)) :
    SimRun im s (repeats p a) 82 (fun t pk c =>
      t.pc = pc base 82 ∧ t.getReg .x12 = ADDR_HOUT ∧ PackedAt t pk ∧ Frame s t ∧ Cost c 104 2) := by
  unfold repeats
  refine SimRun.bind_flat initial (m₂ := 48) ?_
  rintro u b c1 ⟨pu,hu,ou,fu,cu⟩ _
  refine SimRun.bind_flat (secondTail hc u p b pu hu ou) (m₂ := 35) ?_
  rintro v z c2 ⟨pv,hv,ov,fv,cv⟩ _
  obtain ⟨t,n,hn,st,pt,h12,key,rt,mt⟩ := packTail hc.t47 v p z pv hv.x12 hv.x20 hv.x21 ov
  refine (SimRun.of_steps_val (pkRootOf p z) st).conseq hn ?_
  rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
  refine ⟨pt, h12, key, fu.trans (fv.trans ⟨rt, mt⟩), ?_⟩
  simp only [Cost, ExecCost.add, Nat.mul_add] at cu cv ⊢
  omega

theorem run (hc : CodeAt im base CODE_pk_chain) (s : MachineState) (p : Node × Node)
    (a : BitVec 256) (hp : s.pc = base) (hi : RootInput s p)
    (ha : nodeHiBit p.1 = 0) (hb : nodeHiBit p.2 = 0) (ho : HoutAt s a) :
    SimRun im s (repeats p a) 82 (fun t pk c =>
      t.pc = pc base 82 ∧ t.getReg .x12 = ADDR_HOUT ∧ PackedAt t pk ∧ Frame s t ∧ Cost c 104 2) :=
  runFromFirst (legacyTail hc) s p a
    (first hc s p a (hp.trans (BitVec.add_zero _).symm) hi ha hb ho)

/-- The verifier loads the residue supplied by its top join and skips its
recomputation. The two HASH calls and packing are shared with key generation.  Words 8..16, which the
verifier jumps over, hold the start-up fold-stream body and its exit (Yukon V12; RKursatV, submission b9562a43). -/
def surviveCode :=
  (((((((((((CODE_pk_chain.set 5 0x00003337#32).set 6 0x53033a03#32).set 7 0x0280006f#32).set 8 0x00329293#32).set 9 0x005582b3#32).set 10 0x00050393#32).set 11 0x0003b303#32).set 12 0x0065b023#32).set 13 0x00838393#32).set 14 0x00858593#32).set 15 0xfe5598e3#32).set 16 0x00008067#32

shrincs_block pSurvive := symRun ⟨true⟩ (surviveCode.take 8) 0x1000#64 60
shrincs_block p18 := symRun ⟨true⟩ (part 18 15) 0x1000#64 60

/-! Yukon P3v: drop dead `remu` at word 17 of `surviveCode`, so `loopCode` is 73 words (0..16, 18..36, 2 loop words, 35 tail words). -/
def loopCode : List (BitVec 32) := surviveCode.take 17 ++ ((surviveCode.drop 18).take 19 ++ ([0x01e31393#32, 0xfc03c4e3#32] ++ CODE_pk_chain.drop 47))

shrincs_block pL := symRun ⟨true⟩ ((loopCode.drop 33).take 5) 0x1000#64 60
shrincs_block pF := symRun ⟨true⟩ ((loopCode.drop 23).take 9) 0x1000#64 60

theorem pc_shift (base : Word) (i : Nat) (hi : 36 ≤ i) (hb : i < 1000) :
    pc (base - 36#64) (i + 9) = pc base i := by
  unfold pc
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem surviveFirstL (hc : CodeAt im base loopCode)
    (s : MachineState) (p : Node × Node) (z : BitVec 256) (hp : s.pc = base)
    (ho : HoutAt s z) (hsum : s.getMem 0x3530#64 = BitVec.ofNat 64 (pkSumOf p.1 p.2)) :
    SimRun im s (hQuery (wireHRep 3 0 0 8 0 z)) 34 (fun t ans c =>
      t.pc = pc base 33 ∧ Context t p 0 ∧ HoutAt t ans ∧ Frame s t ∧ Cost c 42 1) := by
  have code : CodeAt im base (surviveCode.take 8) := by
    have h := CodeAt.sub hc 0 8 (by decide)
    simpa only [List.drop_zero, Nat.mul_zero, BitVec.add_zero,
      show loopCode.take 8 = surviveCode.take 8 by decide] using h
  have st := symRun_reloc pSurvive rfl code s hp (by
    simp [Result.obligs,pSurvive.res,Oblig.all,Oblig.holds,Addr.eval,E.eval] <;> decide)
  have jump : pSurvive.res.pc.eval s + (base - 0x1000#64) = pc base 17 := by
    change 0x1044#64 + (base - 0x1000#64) = base + 68#64
    simpa only [BitVec.add_zero] using bv_reloc_off base 0#64 0x1044#64 68#64 rfl
  rw [jump] at st
  let t := pSurvive.res.st.toState s (pc base 17)
  have ht : Steps im s 8 8 t := st
  have rt : RegsPreserved allClob s t := SymState.regsPreserved rfl s _
  have mt := SymState.memEq_of_nil (st := pSurvive.res.st) rfl s (pc base 17)
  have c18 : CodeAt im (pc base 17) (part 18 15) := by
    have h := CodeAt.sub hc 17 15 (by decide)
    rwa [show (loopCode.drop 17).take 15 = part 18 15 by decide] at h
  have tu := symRun_reloc p18 rfl c18 t rfl
    (by simp [t,Result.obligs,p18.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      SymState.toState_getReg,pSurvive.res,RegFile.get] <;> decide)
  have e32 : p18.res.pc.eval t + (pc base 17 - 0x1000#64) = pc base 32 := by
    change 0x103c#64 + ((base + 68#64) - 0x1000#64) = base + 128#64
    exact bv_reloc_off base 68#64 0x103c#64 128#64 rfl
  rw [e32] at tu
  let u := p18.res.st.toState t (pc base 32)
  have f : Frame s u := ⟨rt.trans (SymState.regsPreserved rfl t _) (fun _ x => x) (fun _ x => x),
    fun a ha => (outside t _ (st := p18.res.st) (by
      simp [t,p18.res,Addr.eval,E.eval,SymState.toState_getReg,pSurvive.res,RegFile.get]) a ha).trans (mt a)⟩
  have hu : Context u p 0 := by
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl⟩
    exact hsum
  have v : Payload u 0 z := ⟨rfl,ho 0 (by decide),ho 1 (by decide),ho 2 (by decide),ho 3 (by decide)⟩
  have hf : fetch im u = some (.base .ECALL) :=
    (CodeAt.fetch_at hc 32 0x00000073#32 (by decide) u rfl).trans decode_ecall
  have hsu : Steps im s 23 23 u := ht.trans tu
  refine (SimRun.steps_then hsu (call u p 0 z hf hu v)).conseq (by decide) ?_
  rintro t a c ⟨c', ⟨pt,ctx,hout,ft,ct⟩,_,rfl⟩ _
  refine ⟨pt.trans (by change pc base 32 + _ = _; unfold pc; rw [BitVec.add_assoc]; rfl),
    ctx,hout,f.trans ft,?_⟩
  simp only [Cost, ExecCost.add, Nat.zero_add] at ct ⊢
  omega

private theorem stepL (hc : CodeAt im base loopCode) (s : MachineState) (j : Nat) (hj : j < 2)
    (hp : s.pc = pc base 33) (h6 : s.getReg .x6 = header j) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = (if j = 0 then pc base 23 else pc base 38) ∧
      t.getReg .x6 = header (j + 1) ∧ RegsPreserved [.x6, .x7] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have code : CodeAt im (pc base 33) ((loopCode.drop 33).take 5) := CodeAt.sub hc 33 5 (by decide)
  have st := symRun_reloc pL rfl code s hp trivial
  generalize hx : pL.res.st.toState s _ = x at st
  refine ⟨x, st, ?_, ?_, ?_, ?_⟩
  · rw [← hx]
    simp only [SymState.toState_pc, pL.res, E.eval, BinOp.eval, CmpOp.eval, h6]
    interval_cases j
    · exact bv_reloc_off base _ _ _ (by decide)
    · exact bv_reloc_off base _ _ _ (by decide)
  · rw [← hx]
    simp only [SymState.toState_getReg, pL.res, RegFile.get, E.eval, BinOp.eval, h6]
    interval_cases j <;> rfl
  · rw [← hx]; exact SymState.regsPreserved rfl s _
  · rw [← hx]; exact SymState.memEq_of_nil rfl s _

private theorem secondLoop (hc : CodeAt im base loopCode) (s : MachineState) (p : Node × Node)
    (z : BitVec 256) (hp : s.pc = pc base 33) (h : Context s p 0) (ho : HoutAt s z) :
    SimRun im s (hQuery (wireHRep 3 0 0 8 1 z)) 15 (fun t ans c =>
      t.pc = pc base 33 ∧ Context t p 1 ∧ HoutAt t ans ∧ Frame s t ∧ Cost c 14 1) := by
  obtain ⟨w, sw, pw, w6, rw', mw⟩ := stepL hc s 0 (by decide) hp h.x6
  rw [if_pos rfl] at pw
  have cF : CodeAt im (pc base 23) ((loopCode.drop 23).take 9) := CodeAt.sub hc 23 9 (by decide)
  have w10 := (rw' .x10 (by decide)).trans h.x10
  have w12 := (rw' .x12 (by decide)).trans h.x12
  have su := symRun_reloc pF rfl cF w pw (by
    simp [Result.obligs,pF.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,w10,w12,ADDR_HBUF,ADDR_HOUT] <;> decide)
  have e32 : pF.res.pc.eval w + (pc base 23 - 0x1000#64) = pc base 32 := by
    change 0x1024#64 + ((base + 92#64) - 0x1000#64) = base + 128#64
    exact bv_reloc_off base 92#64 0x1024#64 128#64 rfl
  rw [e32] at su
  let u := pF.res.st.toState w (pc base 32)
  have f : Frame s u := ⟨(rw'.mono (by decide)).trans (SymState.regsPreserved rfl w _) (fun _ x => x)
      (fun _ x => x), fun a ha => (outside w _ (st := pF.res.st) (by
      simp [pF.res,Addr.eval,E.eval,w10,ADDR_HBUF]) a ha).trans (mw a)⟩
  have hu : Context u p 1 := by
    refine ⟨(rw' .x5 (by decide)).trans h.x5,?_,w10,(rw' .x11 (by decide)).trans h.x11,w12,
      (rw' .x20 (by decide)).trans h.x20,(rw' .x21 (by decide)).trans h.x21,?_,?_,?_⟩
    · simp only [u,SymState.toState_getReg,pF.res,RegFile.get,E.eval,BinOp.eval]; exact w6
    all_goals simp [u,SymState.toState_getMem,pF.res,memEval,Addr.eval,E.eval,w10,ADDR_HBUF,mw,h.m8,h.m48,h.m56]
  have v : Payload u 1 z := by
    have a : w.getMem 4160#64 = z.extractLsb' 0 64 := (mw _).trans (ho 0 (by decide))
    have b : w.getMem 4168#64 = z.extractLsb' 64 64 := (mw _).trans (ho 1 (by decide))
    have c : w.getMem 4176#64 = z.extractLsb' 128 64 := (mw _).trans (ho 2 (by decide))
    have d : w.getMem 4184#64 = z.extractLsb' 192 64 := (mw _).trans (ho 3 (by decide))
    constructor <;> simp [u,SymState.toState_getMem,pF.res,memEval,Addr.eval,E.eval,BinOp.eval,
      w10,w12,w6,ADDR_HBUF,ADDR_HOUT,a,b,c,d] <;> rfl
  have hf : fetch im u = some (.base .ECALL) :=
    (CodeAt.fetch_at hc 32 0x00000073#32 (by decide) u rfl).trans decode_ecall
  have hsu : Steps im s 14 14 u := sw.trans su
  refine (SimRun.steps_then hsu (call u p 1 z hf hu v)).conseq le_rfl ?_
  rintro t a c ⟨c', ⟨ht, htc, hto, ft, ct⟩, _, rfl⟩ _
  refine ⟨ht.trans (by change pc base 32 + _ = _; unfold pc; rw [BitVec.add_assoc]; rfl),
    htc, hto, f.trans ft, ?_⟩
  simp only [Cost, ExecCost.add, Nat.zero_add] at ct ⊢
  omega

private theorem runFromFirstL (hc : CodeAt im base loopCode) (s : MachineState) (p : Node × Node)
    (a : BitVec 256) (initial :
      SimRun im s (hQuery (wireHRep 3 0 0 8 0 a)) 34 (fun t ans c =>
        t.pc = pc base 33 ∧ Context t p 0 ∧ HoutAt t ans ∧ Frame s t ∧ Cost c 42 1)) :
    SimRun im s (repeats p a) 89 (fun t pk c =>
      t.pc = pc base 73 ∧ t.getReg .x12 = ADDR_HOUT ∧ PackedAt t pk ∧ Frame s t ∧ Cost c 111 2) := by
  have tail : Tail47At im (base - 36#64) := by
    have h := CodeAt.sub hc 38 35 (by decide)
    rw [show (loopCode.drop 38).take 35 = CODE_pk_chain.drop 47 by decide] at h
    change CodeAt im (pc (base - 36#64) (38 + 9)) _
    rw [pc_shift base 38 (by decide) (by decide)]
    exact h
  unfold repeats
  refine SimRun.bind_flat initial (m₂ := 55) ?_
  rintro u b c1 ⟨pu,hu,ou,fu,cu⟩ _
  refine SimRun.bind_flat (secondLoop hc u p b pu hu ou) (m₂ := 40) ?_
  rintro v z c2 ⟨pv,hv,ov,fv,cv⟩ _
  obtain ⟨w, sw, pw, _, rw', mw⟩ := stepL hc v 1 (by decide) pv hv.x6
  rw [if_neg (by decide)] at pw
  have ow : HoutAt w z := fun i h => (mw _).trans (ov i h)
  obtain ⟨t,n,hn,st,pt,h12,key,rt,mt⟩ := packTail tail w p z
    (pw.trans (pc_shift base 38 (by decide) (by decide)).symm)
    ((rw' .x12 (by decide)).trans hv.x12) ((rw' .x20 (by decide)).trans hv.x20)
    ((rw' .x21 (by decide)).trans hv.x21) ow
  refine (SimRun.of_steps_val (pkRootOf p z) (sw.trans st)).conseq (by omega) ?_
  rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
  refine ⟨pt.trans (pc_shift base 73 (by decide) (by decide)), h12, key,
    fu.trans (fv.trans (Frame.trans ⟨rw'.mono (by decide), fun a _ => mw a⟩ ⟨rt, mt⟩)), ?_⟩
  simp only [Cost, ExecCost.add, Nat.mul_add] at cu cv ⊢
  omega

theorem run_survive_loop (hc : CodeAt im base loopCode)
    (s : MachineState) (p : Node × Node) (a : BitVec 256)
    (hp : s.pc = base) (_hi : RootInput s p)
    (_ha : nodeHiBit p.1 = 0) (_hb : nodeHiBit p.2 = 0) (ho : HoutAt s a)
    (hsum : s.getMem 0x3530#64 = BitVec.ofNat 64 (pkSumOf p.1 p.2)) :
    SimRun im s (repeats p a) 89 (fun t pk c =>
      t.pc = pc base 73 ∧ t.getReg .x12 = ADDR_HOUT ∧ PackedAt t pk ∧ Frame s t ∧ Cost c 111 2) :=
  runFromFirstL hc s p a (surviveFirstL hc s p a hp ho hsum)

def loopCodeVf : List (BitVec 32) :=
  [0x00001537#32, 0x4a5003ef#32] ++ loopCode.drop 4

shrincs_block pSurviveVf := Survive.follow ⟨true⟩ 0x1ec8#64 (loopCodeVf.take 2)
  SymState.init [(Survive.hashPC, Survive.hashBody), (0x1ed0#64, (loopCodeVf.drop 2).take 4)]

theorem pc_shiftVf (base : Word) (i : Nat) (hi : 34 ≤ i) (hb : i < 1000) :
    pc (base - 44#64) (i + 11) = pc base i := by
  unfold pc
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem surviveFirstLVf (hh : CodeAt im Survive.hashPC Survive.hashBody)
    (hc : CodeAt im 0x1ec8#64 loopCodeVf)
    (s : MachineState) (p : Node × Node) (z : BitVec 256) (hp : s.pc = 0x1ec8#64)
    (ho : HoutAt s z) (hsum : s.getMem 0x3530#64 = BitVec.ofNat 64 (pkSumOf p.1 p.2)) :
    SimRun im s (hQuery (wireHRep 3 0 0 8 0 z)) 34 (fun t ans c =>
      t.pc = pc 0x1ec8#64 31 ∧ Context t p 0 ∧ HoutAt t ans ∧ Frame s t ∧ Cost c 42 1) := by
  have c0 : CodeAt im 0x1ec8#64 (loopCodeVf.take 2) := by
    simpa only [List.drop_zero, Nat.mul_zero, BitVec.add_zero] using CodeAt.sub hc 0 2 (by decide)
  have c2 : CodeAt im 0x1ed0#64 ((loopCodeVf.drop 2).take 4) := by
    simpa only [show (0x1ec8#64 : Word) + BitVec.ofNat 64 (4 * 2) = 0x1ed0#64 from by decide] using
      CodeAt.sub hc 2 4 (by decide)
  have st := Survive.follow_run pSurviveVf c0 ⟨hh, c2, trivial⟩ s hp
    (by simp [Result.obligs, pSurviveVf.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] <;> decide)
  obtain ⟨t, ht_def⟩ : ∃ u, u = pSurviveVf.res.toState s := ⟨_, rfl⟩
  rw [← ht_def] at st
  have ht : Steps im s 10 10 t := st
  have pt_eq : t.pc = pc 0x1ec8#64 15 := by rw [ht_def]; rfl
  have rt : RegsPreserved allClob s t := ht_def ▸ SymState.regsPreserved rfl s _
  have mt : ∀ a, t.getMem a = s.getMem a := fun a => by
    rw [ht_def]; exact SymState.memEq_of_nil (st := pSurviveVf.res.st) rfl s _ a
  have c18 : CodeAt im (pc 0x1ec8#64 15) (part 18 15) := by
    have h := CodeAt.sub hc 15 15 (by decide)
    rwa [show (loopCodeVf.drop 15).take 15 = part 18 15 by decide] at h
  have t5 : t.getReg .x5 = 0#64 := by rw [ht_def]; rfl
  have t10 : t.getReg .x10 = 0x1000#64 := by rw [ht_def]; rfl
  have t11 : t.getReg .x11 = 64#64 := by rw [ht_def]; rfl
  have t12 : t.getReg .x12 = 0x1040#64 := by rw [ht_def]; rfl
  have t20 : t.getReg .x20 = s.getMem 0x3530#64 := by
    rw [ht_def]; simp only [Result.toState_getReg, pSurviveVf.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
  have t21 : t.getReg .x21 = 5#64 := by rw [ht_def]; rfl
  have tu := symRun_reloc p18 rfl c18 t pt_eq
    (by simp [Result.obligs, p18.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, t10, t12] <;> decide)
  have e30 : p18.res.pc.eval t + (pc 0x1ec8#64 15 - 0x1000#64) = pc 0x1ec8#64 30 := by
    change 0x103c#64 + ((0x1ec8#64 + 60#64) - 0x1000#64) = 0x1ec8#64 + 120#64
    exact bv_reloc_off 0x1ec8#64 60#64 0x103c#64 120#64 rfl
  rw [e30] at tu
  let u := p18.res.st.toState t (pc 0x1ec8#64 30)
  have f : Frame s u := ⟨rt.trans (SymState.regsPreserved rfl t _) (fun _ x => x) (fun _ x => x),
    fun a ha => (outside t _ (st := p18.res.st) (by
      simp [p18.res, Addr.eval, E.eval, t10]) a ha).trans (mt a)⟩
  have hu : Context u p 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [u, SymState.toState_getReg, p18.res, RegFile.get, E.eval, t5]
    · simp only [u, SymState.toState_getReg, p18.res, RegFile.get, E.eval, BinOp.eval]; rfl
    · simp only [u, SymState.toState_getReg, p18.res, RegFile.get, E.eval, t10]
    · simp only [u, SymState.toState_getReg, p18.res, RegFile.get, E.eval, t11]
    · simp only [u, SymState.toState_getReg, p18.res, RegFile.get, E.eval, t12]
    · simp only [u, SymState.toState_getReg, p18.res, RegFile.get, E.eval, t20, hsum]
    · simp only [u, SymState.toState_getReg, p18.res, RegFile.get, E.eval, t21]
    all_goals simp [u, SymState.toState_getMem, p18.res, memEval, Addr.eval, E.eval, t10, t5, ADDR_HBUF]
  have v : Payload u 0 z := by
    have a0 : t.getMem 4160#64 = z.extractLsb' 0 64 := (mt _).trans (ho 0 (by decide))
    have a1 : t.getMem 4168#64 = z.extractLsb' 64 64 := (mt _).trans (ho 1 (by decide))
    have a2 : t.getMem 4176#64 = z.extractLsb' 128 64 := (mt _).trans (ho 2 (by decide))
    have a3 : t.getMem 4184#64 = z.extractLsb' 192 64 := (mt _).trans (ho 3 (by decide))
    constructor <;> simp [u, SymState.toState_getMem, p18.res, memEval, Addr.eval, E.eval, BinOp.eval,
      t10, t12, t5, ADDR_HBUF, ADDR_HOUT, a0, a1, a2, a3] <;> rfl
  have hf : fetch im u = some (.base .ECALL) :=
    (CodeAt.fetch_at hc 30 0x00000073#32 (by decide) u rfl).trans decode_ecall
  have hsu : Steps im s 25 25 u := ht.trans tu
  refine (SimRun.steps_then hsu (call u p 0 z hf hu v)).conseq (by decide) ?_
  rintro t' a c ⟨c', ⟨pt, ctx, hout, ft, ct⟩, _, rfl⟩ _
  refine ⟨pt.trans (by change pc 0x1ec8#64 30 + _ = _; unfold pc; rw [BitVec.add_assoc]; rfl),
    ctx, hout, f.trans ft, ?_⟩
  simp only [Cost, ExecCost.add, Nat.zero_add] at ct ⊢
  omega

private theorem stepLVf (hc : CodeAt im 0x1ec8#64 loopCodeVf) (s : MachineState) (j : Nat) (hj : j < 2)
    (hp : s.pc = pc 0x1ec8#64 31) (h6 : s.getReg .x6 = header j) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = (if j = 0 then pc 0x1ec8#64 21 else pc 0x1ec8#64 36) ∧
      t.getReg .x6 = header (j + 1) ∧ RegsPreserved [.x6, .x7] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have code : CodeAt im (pc 0x1ec8#64 31) ((loopCode.drop 33).take 5) := by
    have h := CodeAt.sub hc 31 5 (by decide)
    rwa [show (loopCodeVf.drop 31).take 5 = (loopCode.drop 33).take 5 by decide] at h
  have st := symRun_reloc pL rfl code s hp trivial
  generalize hx : pL.res.st.toState s _ = x at st
  refine ⟨x, st, ?_, ?_, ?_, ?_⟩
  · rw [← hx]
    simp only [SymState.toState_pc, pL.res, E.eval, BinOp.eval, CmpOp.eval, h6]
    interval_cases j
    · exact bv_reloc_off 0x1ec8#64 _ _ _ (by decide)
    · exact bv_reloc_off 0x1ec8#64 _ _ _ (by decide)
  · rw [← hx]
    simp only [SymState.toState_getReg, pL.res, RegFile.get, E.eval, BinOp.eval, h6]
    interval_cases j <;> rfl
  · rw [← hx]; exact SymState.regsPreserved rfl s _
  · rw [← hx]; exact SymState.memEq_of_nil rfl s _

private theorem secondLoopVf (hc : CodeAt im 0x1ec8#64 loopCodeVf) (s : MachineState) (p : Node × Node)
    (z : BitVec 256) (hp : s.pc = pc 0x1ec8#64 31) (h : Context s p 0) (ho : HoutAt s z) :
    SimRun im s (hQuery (wireHRep 3 0 0 8 1 z)) 15 (fun t ans c =>
      t.pc = pc 0x1ec8#64 31 ∧ Context t p 1 ∧ HoutAt t ans ∧ Frame s t ∧ Cost c 14 1) := by
  obtain ⟨w, sw, pw, w6, rw', mw⟩ := stepLVf hc s 0 (by decide) hp h.x6
  rw [if_pos rfl] at pw
  have cF : CodeAt im (pc 0x1ec8#64 21) ((loopCode.drop 23).take 9) := by
    have h := CodeAt.sub hc 21 9 (by decide)
    rwa [show (loopCodeVf.drop 21).take 9 = (loopCode.drop 23).take 9 by decide] at h
  have w10 := (rw' .x10 (by decide)).trans h.x10
  have w12 := (rw' .x12 (by decide)).trans h.x12
  have su := symRun_reloc pF rfl cF w pw (by
    simp [Result.obligs, pF.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, w10, w12, ADDR_HBUF, ADDR_HOUT] <;> decide)
  have e30 : pF.res.pc.eval w + (pc 0x1ec8#64 21 - 0x1000#64) = pc 0x1ec8#64 30 := by
    change 0x1024#64 + ((0x1ec8#64 + 84#64) - 0x1000#64) = 0x1ec8#64 + 120#64
    exact bv_reloc_off 0x1ec8#64 84#64 0x1024#64 120#64 rfl
  rw [e30] at su
  let u := pF.res.st.toState w (pc 0x1ec8#64 30)
  have f : Frame s u := ⟨(rw'.mono (by decide)).trans (SymState.regsPreserved rfl w _) (fun _ x => x)
      (fun _ x => x), fun a ha => (outside w _ (st := pF.res.st) (by
      simp [pF.res, Addr.eval, E.eval, w10, ADDR_HBUF]) a ha).trans (mw a)⟩
  have hu : Context u p 1 := by
    refine ⟨(rw' .x5 (by decide)).trans h.x5, ?_, w10, (rw' .x11 (by decide)).trans h.x11, w12,
      (rw' .x20 (by decide)).trans h.x20, (rw' .x21 (by decide)).trans h.x21, ?_, ?_, ?_⟩
    · simp only [u, SymState.toState_getReg, pF.res, RegFile.get, E.eval, BinOp.eval]; exact w6
    all_goals simp [u, SymState.toState_getMem, pF.res, memEval, Addr.eval, E.eval, w10, ADDR_HBUF, mw, h.m8, h.m48, h.m56]
  have v : Payload u 1 z := by
    have a : w.getMem 4160#64 = z.extractLsb' 0 64 := (mw _).trans (ho 0 (by decide))
    have b : w.getMem 4168#64 = z.extractLsb' 64 64 := (mw _).trans (ho 1 (by decide))
    have c : w.getMem 4176#64 = z.extractLsb' 128 64 := (mw _).trans (ho 2 (by decide))
    have d : w.getMem 4184#64 = z.extractLsb' 192 64 := (mw _).trans (ho 3 (by decide))
    constructor <;> simp [u, SymState.toState_getMem, pF.res, memEval, Addr.eval, E.eval, BinOp.eval,
      w10, w12, w6, ADDR_HBUF, ADDR_HOUT, a, b, c, d] <;> rfl
  have hf : fetch im u = some (.base .ECALL) :=
    (CodeAt.fetch_at hc 30 0x00000073#32 (by decide) u rfl).trans decode_ecall
  have hsu : Steps im s 14 14 u := sw.trans su
  refine (SimRun.steps_then hsu (call u p 1 z hf hu v)).conseq le_rfl ?_
  rintro t a c ⟨c', ⟨ht, htc, hto, ft, ct⟩, _, rfl⟩ _
  refine ⟨ht.trans (by change pc 0x1ec8#64 30 + _ = _; unfold pc; rw [BitVec.add_assoc]; rfl),
    htc, hto, f.trans ft, ?_⟩
  simp only [Cost, ExecCost.add, Nat.zero_add] at ct ⊢
  omega

theorem run_survive_loopVf (hh : CodeAt im Survive.hashPC Survive.hashBody)
    (hc : CodeAt im 0x1ec8#64 loopCodeVf)
    (s : MachineState) (p : Node × Node) (a : BitVec 256)
    (hp : s.pc = 0x1ec8#64) (_hi : RootInput s p)
    (_ha : nodeHiBit p.1 = 0) (_hb : nodeHiBit p.2 = 0) (ho : HoutAt s a)
    (hsum : s.getMem 0x3530#64 = BitVec.ofNat 64 (pkSumOf p.1 p.2)) :
    SimRun im s (repeats p a) 89 (fun t pk c =>
      t.pc = pc 0x1ec8#64 71 ∧ t.getReg .x12 = ADDR_HOUT ∧ PackedAt t pk ∧ Frame s t ∧ Cost c 111 2) := by
  have tail : Tail47At im (0x1ec8#64 - 44#64) := by
    have h := CodeAt.sub hc 36 35 (by decide)
    rw [show (loopCodeVf.drop 36).take 35 = CODE_pk_chain.drop 47 by decide] at h
    change CodeAt im (pc (0x1ec8#64 - 44#64) (36 + 11)) _
    rw [pc_shiftVf 0x1ec8#64 36 (by decide) (by decide)]
    exact h
  unfold repeats
  refine SimRun.bind_flat (surviveFirstLVf hh hc s p a hp ho hsum) (m₂ := 55) ?_
  rintro u b c1 ⟨pu, hu, ou, fu, cu⟩ _
  refine SimRun.bind_flat (secondLoopVf hc u p b pu hu ou) (m₂ := 40) ?_
  rintro v z c2 ⟨pv, hv, ov, fv, cv⟩ _
  obtain ⟨w, sw, pw, _, rw', mw⟩ := stepLVf hc v 1 (by decide) pv hv.x6
  rw [if_neg (by decide)] at pw
  have ow : HoutAt w z := fun i h => (mw _).trans (ov i h)
  obtain ⟨t, n, hn, st, pt, h12, key, rt, mt⟩ := packTail tail w p z
    (pw.trans (pc_shiftVf 0x1ec8#64 36 (by decide) (by decide)).symm)
    ((rw' .x12 (by decide)).trans hv.x12) ((rw' .x20 (by decide)).trans hv.x20)
    ((rw' .x21 (by decide)).trans hv.x21) ow
  refine (SimRun.of_steps_val (pkRootOf p z) (sw.trans st)).conseq (by omega) ?_
  rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
  refine ⟨pt.trans (pc_shiftVf 0x1ec8#64 71 (by decide) (by decide)), h12, key,
    fu.trans (fv.trans (Frame.trans ⟨rw'.mono (by decide), fun a _ => mw a⟩ ⟨rt, mt⟩)), ?_⟩
  simp only [Cost, ExecCost.add, Nat.mul_add] at cu cv ⊢
  omega

end ShrincsGolfCandidate.S2769.Machine.Pk

end E1PkCalls
