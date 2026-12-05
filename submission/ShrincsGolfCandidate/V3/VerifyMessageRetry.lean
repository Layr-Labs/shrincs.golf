import ShrincsGolfCandidate.V3.VerifyInput
import ShrincsGolfCandidate.V3.ShortVerify

namespace ShrincsGolfCandidate.V3.VerifyMessageRetry

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon Spec Requests BgsCode VerifyInput RetryMachine

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def Protected (start now : MachineState) : Prop :=
  ∀ a : Word, a.toNat < 0x2000 ∨ (0x23e0 ≤ a.toNat ∧ a.toNat < 0x2430) →
    now.getMem a = start.getMem a

def words (r : Node) (m : Message) (c : Nat) : Fin 8 → Word :=
  ![w0HMsg c, 0, r.1, r.2, m.extractLsb' 0 64, m.extractLsb' 64 64, m.extractLsb' 128 64, m.extractLsb' 192 64]

def Packet (s : MachineState) (r : Node) (m : Message) (c : Nat) : Prop :=
  ∀ i : Fin 8, s.getMem (BitVec.ofNat 64 (0x2000 + 8 * i.val)) = words r m c i

private theorem packet_query {s : MachineState} {r : Node} {m : Message} {c n : Nat}
    (call : Call .message s n) (p : Packet s r m c) :
    hashInput s = reqHMsg c r m := by
  rw [hashInput_block1 s call.arg0 call.length]
  exact qBlock1_congr (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7)

private theorem packet_of_query {s : MachineState} {r : Node} {m : Message} {c n : Nat}
    (call : Call .message s n) (eq : hashInput s = reqHMsg c r m) : Packet s r m c := by
  let f : Fin 8 → Word := ![s.getMem 0x2000, s.getMem 0x2008, s.getMem 0x2010, s.getMem 0x2018,
    s.getMem 0x2020, s.getMem 0x2028, s.getMem 0x2030, s.getMem 0x2038]
  have first := (hashInput_block1 s call.arg0 call.length).symm.trans eq
  have payload := congrArg (fun q : Query => q.2.extractLsb' 0 512) first
  change (packWords 8 f).extractLsb' 0 512 = (packWords 8 (words r m c)).extractLsb' 0 512 at payload
  have same := packWords_injective ((BitVec.extractLsb'_eq_self (x := packWords 8 f)).symm.trans
    (payload.trans (BitVec.extractLsb'_eq_self (x := packWords 8 (words r m c)))))
  intro v
  have addr : s.getMem (BitVec.ofNat 64 (0x2000 + 8 * v.val)) = f v := by fin_cases v <;> rfl
  exact addr.trans (congrFun same v)

structure Head (start : MachineState) (r : Node) (m : Message) (c n : Nat) (s : MachineState) : Prop where
  call : Call .message s n
  hregs : HMsgRegs s
  left : n < 10
  bound : c + n < 2 ^ 26
  packet : Packet s r m c
  preserves : Protected start s

structure Accepted (start : MachineState) (d : BitVec 256) (t : MachineState) : Prop where
  pc : t.pc = 0x1294
  src : t.getReg .x31 = 0x2000
  dst : t.getReg .x3 = 0x2200
  words : DigestWords t d
  passed : hmsgAccept d = true
  preserves : Protected start t

private theorem addCounter (c : Nat) (bound : c + 1 < 2 ^ 26) :
    w0HMsg c + 256 = w0HMsg (c + 1) := by
  unfold w0HMsg
  rw [Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt (by omega : c < 2 ^ 26)]
  change BitVec.ofNat 64 (3 + 256 * c) + BitVec.ofNat 64 256 = _
  rw [ofNat64_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

private theorem trial (h : Hash) (start : MachineState) (r : Node) (m : Message)
    (i c n : Nat) (s : MachineState) (st : Head start r m c n s) :
    ∃ k cy t, k ≤ 32 ∧ cy ≤ 160 ∧
      Trace Images.verifyImage (fun _ => h) i s k cy 1 1 t ∧
      (if ftsPass h r m c then Accepted start (h (reqHMsg c r m)) t
       else if n = 0 then t.pc = 0x1edc else Head start r m (c + 1) (n - 1) t) := by
  let q := reqHMsg c r m
  let d := h q
  let hashed := writeHash s d
  have one : Trace Images.verifyImage (fun _ => h) i s 1 130 1 1 hashed :=
    Trace.oneHash (call_fetch .message s st.call.pc) st.call.selector (call_valid .message s _ st.call)
      (packet_query st.call st.packet) (by change 0 < 6; decide)
  obtain ⟨kd, a, hk, check, pc, mem, src, dst, retry, hregsA, regs⟩ :=
    hmsg_checks s d st.call.pc st.call.arg2 st.hregs
  have path := one.trans (Trace.ofSteps check)
  have keep (x : Word) (hx : x.toNat < 0x2220 ∨ 0x2238 < x.toNat) :
      a.getMem x = s.getMem x := (mem x).trans
        (writeHash_frame_outside s d x 0x2220 st.call.arg2 (by decide) hx)
  have preserves : Protected start a := fun x hx => (keep x (by omega)).trans (st.preserves x hx)
  by_cases ok : ftsPass h r m c = true
  · have accept : hmsgAccept d = true := ok
    refine ⟨_, _, a, by omega, by omega, path, ?_⟩
    rw [if_pos ok]
    exact ⟨pc.trans (if_pos accept), src.trans st.call.src, dst.trans st.call.dst,
      regs accept, accept, preserves⟩
  · have no : ¬ hmsgAccept d = true := ok
    obtain ⟨kr, cr, u, hkr, hcr, more, frame, live, dest⟩ :=
      advance .message a n (pc.trans (if_neg no)) st.left (retry.trans st.call.retry)
        (src.trans st.call.src) (dst.trans st.call.dst)
    refine ⟨_, _, u, by omega, by omega, path.trans (Trace.ofSteps more), ?_⟩
    rw [if_neg ok]
    by_cases zero : n = 0
    · rw [if_pos zero] at dest ⊢
      exact dest
    · rw [if_neg zero] at dest ⊢
      have hregsU : HMsgRegs u :=
        ⟨(live .x19 (by decide)).trans hregsA.r19, (live .x20 (by decide)).trans hregsA.r20,
         (live .x21 (by decide)).trans hregsA.r21, (live .x23 (by decide)).trans hregsA.r23⟩
      refine ⟨dest.1, hregsU, by have := st.left; omega, by have := st.bound; omega, ?_, ?_⟩
      · intro v
        by_cases z : v = 0
        · subst v
          change u.getMem 0x2000 = w0HMsg (c + 1)
          have hdr : s.getMem 0x2000 = w0HMsg c := st.packet 0
          rw [dest.2, keep _ (Or.inl (by decide)), hdr]
          exact addCounter c (by have := st.bound; omega)
        · let addr : Word := BitVec.ofNat 64 (0x2000 + 8 * v.val)
          have vlim := v.isLt
          have nv : 0 < v.val := by by_contra! neg; apply z; exact Fin.ext (by omega)
          have ad : addr.toNat = 0x2000 + 8 * v.val := Nat.mod_eq_of_lt (by omega)
          have nonzero : addr ≠ 0x2000 := by
            intro eq; have h := congrArg BitVec.toNat eq; change addr.toNat = 8192 at h; omega
          change u.getMem addr = _
          rw [frame _ nonzero, keep _ (Or.inl (by omega)), st.packet v]
          fin_cases v <;> first | rfl | exact False.elim (z rfl)
      · intro x hx
        have ne : x ≠ 0x2000 := by intro eq; rw [eq] at hx; revert hx; decide
        exact (frame x ne).trans (preserves x hx)

theorem message_trace (h : Hash) (msg : Message) (pk : PublicKey) (w : Short) :
    let s0 := Selective2940Loader.afterWiden (loaded msg pk w) w
    let sig := decodeSig w
    let tries := if validShort w then findCtrSteps (ftsPass h sig.rand msg) kFts sig.ctrFts.toNat else 0
    ∃ k cy t, k ≤ 2600 ∧ cy ≤ 6200 ∧
      Trace Images.verifyImage (fun _ => h) 0 s0 k cy tries tries t ∧
      (if validShort w then
        match ftsRecCtr h msg sig with
        | none => t.pc = 0x1edc
        | some c => ∃ start, StartupState msg pk w start ∧ Accepted start (h (reqHMsg c sig.rand msg)) t
       else t.pc = 0x1edc) := by
  intro s0 sig tries
  obtain ⟨ks, cs, start, hks, hcs, pre, hst⟩ := startup_path msg pk w
  by_cases hv : validShort w
  · rw [if_pos hv] at hst
    have hlim : counterAt sig 0 + CounterWire.groupSize 0 ≤ 2 ^ counterBits 0 := decoded_headroom w hv 0
    change sig.ctrFts.toNat + 10 ≤ 2 ^ 26 at hlim
    have hhead : Head start sig.rand msg sig.ctrFts.toNat 9 start :=
      ⟨hst.call, hst.hregs, by decide, by omega, packet_of_query hst.call hst.packet, fun _ _ => rfl⟩
    obtain ⟨k, cy, t, hk, hc, path, out⟩ :=
      RetryTrace.firstPassing (trial h start sig.rand msg) 9 0 sig.ctrFts.toNat start hhead
    refine ⟨k + ks, cs + cy, t, by omega, by omega, ?_, ?_⟩
    · have htries : tries = findCtrSteps (ftsPass h sig.rand msg) kFts sig.ctrFts.toNat := if_pos hv
      rw [htries]
      exact Trace.ordinary (show Steps Images.verifyImage s0 ks cs start from pre) path
    · rw [if_pos hv]
      change match ftsRecCtr h msg sig with
        | none => t.pc = 0x1edc
        | some c => Accepted start (h (reqHMsg c sig.rand msg)) t at out
      cases hf : ftsRecCtr h msg sig with
      | none => simpa [hf] using out
      | some c =>
        rw [hf] at out
        exact ⟨start, hst, out⟩
  · rw [if_neg hv] at hst
    have htries : tries = 0 := if_neg hv
    refine ⟨ks, cs, start, by omega, by omega, ?_, ?_⟩
    · rw [htries]; exact Trace.ofSteps (show Steps Images.verifyImage s0 ks cs start from pre)
    · rw [if_neg hv]; exact hst

end ShrincsGolfCandidate.V3.VerifyMessageRetry
