import ShrincsGolfCandidate.Bgs4.D180Gamma

/-!
# Anchorless D180 gamma stream (sign image data)

The signer's copy of the select table: the Elias-gamma gaps of all `5351` successive D180 ranks,
starting from rank `0` at bit `0`, with no anchors (`12,601` bits, `1,576` bytes). Bit `p` is bit
`p % 8` of byte `p / 8`; each gap `n` is written as `bitlen n - 1` zeros, then `n` MSB first.
Signing cycles are not budgeted, so the signer decodes from the start of the stream.
-/

namespace ShrincsGolfCandidate.Bgs4

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Codebook

def d180SeqPacked : Nat := 0x14d38918024c993cc13200927df792e3defbd7f7f6c41008a0093dfbc8102694560781f7c856baf5f5faae8faeababb5faf423d9312cf3a55024c99436baf5f5fafd0baf975495baff9bee454f327fc1100140927bf793e09264fbc9c381efbf7e16baf5f5fafa8ffd57576bf5f88f7dfbb6c9fa0c0c186baf5fbfa3ffebfd7ebf91a493a74e9d7ec269a6cb3a6bf4ee45279d3dfa304931877bee4ec56baf5f5fafa8dd93a6ce6bfc269659e59df4a59679e317a7353004992ce60074004d2cb22070690189264e4e4f8ef7dc9fbc998d6a003010d42cd8ca02bd590671534f751f7cbb5411a2d03a5a0bbdd7d7ebf46ec8a454b3ffe13ca899ce9af674834400ce48810249d32726cbe00884022a9b04ce7f5669b6af69a5ffa0c0110818bffc339cf24f9194e73cb3bc9a64d9e5927ff864c09efbedc293f55d5fafe51269a6cf3bfa529608e794ff4b3ce78a3d67c7224031e14936784064c850ef7df7f6e3bd93efef20b019957ef450b75555afd7f737645454d3d7ece5b1149674fb280b75fbfbcebdd34e9aff88934b39e49ffd29ce79649ff4c9b3cb34afd0493a0456aebd7ef208ebdd34d95ffb0ce08e69ffa3820418fec6782121f659e7963ffebaf5f5e411fff5faabafd7349a59e72cf2134b040871f60408c87b3c11d0fc10b0bca0025326a1ddef7ef27c494b296786c0932650eed7afafee63af75f5fafd73110e6ca0067a4a14d3de4f41e07c2c2a555c285454b3faf34f977c5a7b2a049f7a6215d7aad7ebea37a4544ce6bfc269a2673a7bb2c58200940b4112094d3de4f4b1b8020d013b011cd2fa49edaa969fbffc3039683f46808e59ea9011cf29fe9a6cb3a64ffd4819daf5fbd042e264e9f6bebd86704724ffe8e0811ca7fa59e084857a74f9c082a80656400c24c9f7f7c5194f793d27c0f3e1cd35d808e64fa4927153cc9fd5880880507392f010cfeb011ca7f632cf2cd3bf9c0450c040a011ede0239fac0438fa808c87b3ce79a37ffaebd7ef279d7ba78cfffe2519c10239fa4040871f501190fe704743fdb3cd1cc4804934875aebd7d79047d75ebebf5fa3af75fbfbc986052d75ebebfbcfffafdebeff66ec9d3a74ebf6124544ce74f5660a811f5afbaffebf3a8c67927ff90ce08e69ffa38239d1ff4b3ce78a3dae249d023fd7eaa275b11219ce59ff680811cfd6023c7a808c87b3c10d0ffff5ebebc9e22519cb3cff780811f441e3860fd0e87b3ce243ffafb9393ffffd2339e08e7e901021c7dc321fa1d0fc10b0fef2643f180524e83093264f45a052d05aebd7d7b1ffaf5f5fafd1d7bafdfdfdc20775c99855affafafe11fffffffd7ff3ffdf7ee4fff657eb55d52faffe90e813dd3c56baf5f5fd1fffffd7ebf91f5f74e9d3afd84f726cb3a6bf4a78d0a79200c9061264c9e93c027bafde823ebaf5f5fde9c93dd7d7c9e4f10261d6baf5f5fde2fd7df727fff4dd93a74e9d7f249ee4e9d393af8a0249d2823afffff5faf17764e9d35ff2124d2ce79a7fe94b0472c93fe993d2cd9a57d5377bdc823ad7fd7d7f79ffe4e9d35ff11269608e69fa652c11cf29fe9678239a3ecf39e043b8049326488724c9f7927804f75fbd042ebaf5f5fde4e65e55f5fdfdfa8023a4a9557d7eb11dd93274fbff54249d3cd393ff269a6cb327df6829a047d75efbff5ea28ce734fffc70472cffa3820438fb19679e48fff89249608fffd7d6bfb104a338219fff1c102047d6023c7a808c87b3c1150fffffffd7f79d64d2cb24fffe3820408fa40408f1ea02321fc08e87b39587881aebef1d6baf5f5fc23ff5ebebf5fdcebcababbbfbd1016f490475affff5fac8eec993a75fecd249d3cb3df5a4d344c11a7bf902dafb9e74bd9327fffae519ce59fff1c102195e901021c7d8cf04443ffc4f49608ffeb34f5dd121c11cafbc0428e883c7b8143b3c11d0fffc9922f25989a3c73fde02147cc18c1ba0fc10b0ff934d366bffc94b020473f441e3a60fa0fc2c3ebfebf1f3086d75d4557ffffa11fffffffffcfffaf5fffffa7ebee9d3a75fc9269a6cf34f7c85ae20bfffffaf3fffffffffe9d269a7927afd09a704734d7d34e08e794ff4b3c111055ffffebf79ffff7dfffe8c3382395f780851d1078f7028767823a1fffb264fffd378e08e57d9068f305181f042c35d232cf39fec83479836203e1c3a4d2cf3967f44010d306302a01070fffffff

def seqByte (i : Nat) : Byte := BitVec.ofNat 8 (d180SeqPacked >>> (8 * i))

def d180SeqData : List Byte := (List.range 1576).map seqByte

theorem d180SeqData_length : d180SeqData.length = 1576 := by
  simp [d180SeqData]

theorem seqByte_eq (i : Nat) (hi : i < 1576) : seqByte i = d180SeqData.getD i 0#8 := by
  simp [d180SeqData, List.getD_eq_getElem?_getD, hi]

def seqBit (p : Word) : Word :=
  ((seqByte (p.toNat / 8)).zeroExtend 64 >>> ((p &&& 7#64).toNat % 64)) &&& 1#64

/-- Same gap reader as `gammaRead`, over the anchorless stream. -/
def seqRead : Nat → Word → Word → Word → Option GammaGap
  | 0, _, _, _ => none
  | fuel + 1, p, a, remaining =>
      if p.toNat < 12608 then
        let a' := (a <<< 1) + seqBit p
        let next := (if a' = 0 then remaining + 2 else remaining) + (-1 : Word)
        let cost := if a' = 0 then 13 else 12
        if next = 0 then
          some ⟨p + 1, a', cost⟩
        else
          (seqRead fuel (p + 1) a' next).map fun g => { g with cost := cost + g.cost }
      else none

def seqAdvance (c : GammaCursor) : Option GammaCursor :=
  (seqRead 21 c.pos 0 1).map fun g =>
    ⟨g.pos, c.rank + g.value, c.cost + (g.cost + 5)⟩

def seqWalk : Nat → GammaCursor → Option GammaCursor
  | 0, c => some c
  | n + 1, c => (seqAdvance c).bind (seqWalk n)

/-- Gap-loop cycles of the longest lookup (rank `5351`, all `12,601` bits). -/
def seqMaxCycles : Nat := 181592

def seqStart : GammaCursor := ⟨0#64, 0#64, 0⟩

def seqCheckRow (i : Nat) (c : GammaCursor) : Bool :=
  c.rank.toNat == d180SelN i && c.cost ≤ seqMaxCycles

def seqCheckFrom : Nat → Nat → GammaCursor → Bool
  | 0, i, c => seqCheckRow i c
  | n + 1, i, c =>
      seqCheckRow i c &&
        match seqAdvance c with
        | none => false
        | some next => seqCheckFrom n (i + 1) next

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seqCheck : seqCheckFrom 5351 0 seqStart = true := by decide +kernel

theorem seqCheckFrom_spec {fuel i : Nat} {c : GammaCursor}
    (h : seqCheckFrom fuel i c = true) {n : Nat} (hn : n ≤ fuel) :
    ∃ out, seqWalk n c = some out ∧ seqCheckRow (i + n) out = true := by
  induction n generalizing fuel i c with
  | zero =>
    refine ⟨c, rfl, ?_⟩
    cases fuel with
    | zero => exact h
    | succ fuel =>
      rw [seqCheckFrom, Bool.and_eq_true] at h
      exact h.1
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [seqCheckFrom, Bool.and_eq_true] at h
      cases hnext : seqAdvance c with
      | none => simp [hnext] at h
      | some next =>
        obtain ⟨out, hout, hrow⟩ := ih (by simpa [hnext] using h.2) (by omega : n ≤ fuel)
        exact ⟨out, by simp [seqWalk, hnext, hout], by simpa [Nat.add_assoc, Nat.add_comm 1 n] using hrow⟩

/-- Every legal lookup, decoded from the start of the stream, returns the original rank within
    `seqMaxCycles` gap-loop cycles. -/
theorem seqLookup_spec (k : Nat) (hk : k < 5352) :
    ∃ out, seqWalk k seqStart = some out ∧
      out.rank.toNat = d180Sel k ∧ out.cost ≤ seqMaxCycles := by
  obtain ⟨out, hout, hrow⟩ := seqCheckFrom_spec seqCheck (by omega : k ≤ 5351)
  rw [Nat.zero_add, seqCheckRow, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrow
  exact ⟨out, hout, hrow.1.trans (d180SelByte_eq k hk).symm, hrow.2⟩

end ShrincsGolfCandidate.Bgs4
