-- Modified 2026-12-18 by Kasimir. Carry the clipped 2,753-byte signer offer and its table witnesses.
import ShrincsGolfCandidate.ProofArchive
import ShrincsGolfCandidate.Match.Machine.ULoop
import ShrincsGolfCandidate.Match.Machine.SrGo
import ShrincsGolfCandidate.Match.Machine.SrSum
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine ShrincsGolfCandidate.S2769.Machine.Sr.Z ShrincsGolfCandidate.S2769.Machine.Sr.Top
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
proof_archive 945 "lVM9bxMxGN77K57xDqITKRVDREBqQBQJ0UiRYKgqy5fYPauOndpO4FQqdUJlZWEsAxKwsrDDzo/IL+G17y4RDKjc9H487/O8H75QCevEHFJpzfhsxc1U4PzXNwzwnIcLnBsN48gbTwLWb9/j0PGpFiM7X+CA+2qyEFNk+9Zq/PwQQfkFBjugb311iUw2PDmyiqwDruU472HMQ/XUrCi9NKgp0dUnAIYPEgFQFR7rd59QF7vRuvpMNMUZhjg6Tr3E+BkhPnaBWHC/geekGYcag4ZphpCocmJ+gzs9VKSC9fUXLZiTuofYiYARMcxLv3Sz5K6vv6YKidvot1Vlndpzr3CUBI6T6xdaBaakT96P7xCv+TTcWALgdIATy7Vvh3dCKgK3uypKZWbIFuSx4NQKLEezPRb5HrK2ypaBKxNl7WkPPhA7BkPUbXrmFR3OGt0FUtutTU3/JTq3xjZr3LwNuVWu6j+k6V58JVD1o2BVF/1NfKsKHgiwSWx2VNawc3HCmy2xZqgu2G3ov9fKy9KJFehJZap7iAO8tAShFidP2HjE5p5J7ui8+yq8ENPCSoLh3h6yPdyCyjuSpf8Xy5L5YBc3YRlFFrPleaZ8oB8oleHubh45s9Hho8ctZzFzRKzyIvBTmmvnNw=="
shrincs_block f0 := symRun {} ((CODE_SG_ms_far.drop 0).take 1) (fP 0) 60
shrincs_block f1 := symRun {} [0x16d0206f#32] (fP 1) 60
shrincs_block f2 := symRun {} ((CODE_SG_ms_far.drop 2).take 1) (fP 2) 60
shrincs_block sC := symRun {} (usC 7 2) (usP 7) 60
shrincs_block sD := symRun {} (usC 9 5) (usP 9) 60
shrincs_block sE := symRun {} (usC 14 1) (usP 14) 60
proof_archive 3658 "zVfNbuM2EL7nKQbYi9Sqgqkk3k12s8XWMRYFmsZI0JNhCLRMyWr0Z5JynKKHYntJn2IvBbp9gt77KH6SDknJie3Iilu0qAVbEjUzHH7zzUdZTlnOWQoh5T4vM7BiOIVvqbTBmqrLGM6gA8v7T/rKw2GBoxc0mMYZu5ZUMmVZBDgoXDydAZ2Adf3eH/T8VPiCUR5M4Qt41XnRPbIhtuH0APCzvP8ZpAPXkhUCRBxlX6c0YiCA4CHx8W8gTTwrDqss5JRlYEKXxM/DkHEBLBEMSjGAE1t7Wcv7n4A76B0xecUi4OgrVjfGSNnQyuYCV09rG3NzegbjO0xzSucMGC5N2cfwBg6dluVhnHCAJx0BJiyIJwwD8VsYMhy2cDBPWUTtEVAJiJt6GFDBBCDct7GcAg8T+FH94qM//wC2oAHi8fGT74C4S6/KzBd5mU0g7IDVyyfsnXRFOYZAX/qYGuaF1US8iJ7PJGHbiK2qkxoScVrA8IqJMpFuPk7iSDgYz+UMz5fq3qVJMrIdqI3zLLlbechcF94vggevvsvmNBnBm9dvqxkdXWeAEFmFNXgL13ep9kOHSAzQi/E5QzSDJB8rwIYjWy9egI8OdZ6YxMoxZWl/hoX3szipTZcff28DytsNlLcvUN7fAsr7HwAlq24XMi/825xPkNtW7/K8/wCHO+F5AcR2Jb1hiAxO11mQ7qTjdbrhi0NvtM7ttYjfl4jAPxMIsr9AlNhx/0rnTwN1v4s6ZJ06Vaev0DVNrnq8mZxETdPGOLLNOA1SO+vIbtb9h5wLEkYzs8e0MaSSc0uohziM0GPdj47wEdEsWaOIXNFqk1WvDnXNtznUxUNzSMe5Wlvy0F0cO+AuuurHezlCc7k3dWYE096e9xgPX1mucUCcNwhU6SsqwQl67SNQ4nyLLnVehcrLMgY1UUDYBkHcaB8h7SHSZstV5SDHDzstOVotFlr4V6di+OdALy0ui+p6zGZ+HIY+m410pGBKM0TJakrDNxn4No762sN0VZBnEX/Ho+WHD+gstcUjuDYaVMPAFQytZd/GSa27oVMqxtczpKR6bUDGPIF3I4V2thMGj1jGOE3iHxhsRlWNowTns0qGYvRF4VPLN6qEVqPXNRRamwqibFmIjViJ05f4nRFXcpopANZo2t9NU6TFxkZamglgB1X7W1StpI2vkniuNJU7Cv+gdlSpndUMM0YBatdzYxmpbV4xWojebxLalQCGNE6eqX/hwNb0adG3w6NutRFWm5y7IB31qqx65mnl8/AwcrZFf9LZQ+sQEEOY1i1I9Bq3IAX4xn4oertJ9hLz30sLew1b5+42fsa+RsdjzuaQznsJ1uqbWEgFqSbkYyk5cXRVKlU5EJKXgSw5g4s5WMXqz5YCfpMUpzBQ72K3U8b1nwikjiHFDSx/+RVI96nXoxs8JFprPjVTp9CNH4ktHdTrEToErlzlpNZ/WUqBeMPQ+u4r+FxJswPm6tizNW0O/gI="
variable {T : Tab} {U : Up}
proof_archive 2696 "1VXRauNGFH3fr7jQh1isEJFksnGyWeiGpJTiJsTuwrKkYqxcWdq1JHtm7GxZFgqFkuf+wD62hf2Kfoq/pGdGki2ndrqFvJRkIt2ZO/eee+49kdJyHuu5ZDqfjKkzpCMaipFDHYW3vojTrOCBFpod2JeynNJtypKfEHGxwNYZ/g5JwdYjmMobs+5zTp2XmX7FsVcm3wtNB12E9s7pKfn7XcehE7p/PPT0CEGSiQHg3dI+hfDyvzroPtEplxIhAdBLyrmkD/exfaROgi1TAbAAfFrXcfEdDQ3wi3coyEC74jF574MKCII7tLz7vYV6h9N2vPauCb318CkFqwyojOivzw/Qs3nlhPbxpKMTGv2Eu6lYMKXnxk5B42pH1zuWumqrb6g5619cvY5evh6eDRAqoB8R17jKZNI4ctOs+8VuqbXVugoSyVt6k3iYAE9Nr4+J34tYk7g5pIiiVYY9pHiozO2Z6nObaR3RJGQXMa/N5Nl0y09/lOAeaMqcx8JpvbqUII5Lu8/rGlRa3j48sw0c05NmLhNZ5lSVr8UIW60koTVuOM5u2OJIJiCospef/lwNc74YaIjp3qR+wWRPY9s5PAw/NPgmujyNchUpFjJOyfcPQJ2dt+XdL6Rd6i8o7B6QIm3nVa+b7u83g2YOBpqnilQ2Lr7NxZhx4Rl+qkvLu59JuNVdw5TARbU2mjktR1pkhe2MD/YDrBCri8KNT1LJNx1uuCq4zrC451Lu167jckCdC+llhSQlv9Y/OMBjai99S7BpXhmsRq8MnXpITNIsiQoUWHavCX2c+Zvp4DDDmmJJrDyoUyr0I3o7z6ekfFwCw5v3UMkUi7FmWBIrD5vKRDaJ5LwgFSBwo4ArdApMq0vJiuWCb9D10wkKUaG9BH+wIenkBXVkiHezkxoTm7ZKXrDUlB5TLBQreDw/ftEMl+NpKQpFnY4MSK4sIJfI+Z+jOQ1qU8bRjmmogNsc86LOOAua3LOwiZFjLOoKhS0vD0msAedBy8p9GE5b1oZqPPD7zCq1gugaZOC7asOVW0ePTHyTT9gz0x74uWZrU2+nExbF4wvuMGj0Nh+BJb/brb9btPz1t5YGD8NtEuzt+rQ0ksoKLUvMJqA9ssAuH1Vgtb+xufdlgkuEtJoJ2v8y2+JbfagMs0GbWjOEGKKoNVL+2rJsOVvV+w/lxmYq1tIl/n+Ll3t7lhwgitq0buRbEcW9Hbrz/Q3h7RZ8S49WAy1N/rvmK8H29oxO/wY="
end ShrincsGolfCandidate.S2769.Machine.Sr.UO
namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Scheme Survive.Link Packed
open ShrincsGolfCandidate.S2795.Machine.Specs
proof_archive 1037 "jZK/btswEMZ3P8UBWSTYMCRLiVUDHlo3Q4AWNRCgGYoioKhTzFr/QFG1u3UqMvcFMrZ5LT1J7ygJleMOtQcdeT/ed/x4CaawU2ZTJgirNWw+vL2+b+5pZ27EHsH3YTqFT97R8/xFJF8FF8FiZleBJ31efZ4kVAKPytTg5EIVUEtRwAreKPMRJQQLlxbXNr9aTwDap9+M2SqeH3lXSwrTNBzCJO5DrtM+Pdv6cZl8AycVKgNzUC/KOxprQ1vvFH2cvwm3EzyIbG/vRzdx7FXod2mbn3FF0oyFn6Y+pnwfiw2WcNwJroBVXNediDjW+BVqU1bbDcnelTph77zjIgjCi6twIMrGnAPRCKiU3J8RoTciWPuMWI5FCjyeqyytSm10I02jkZwp9piAo3ICb3LxgOSazGix1WVlHz5TVYXJ/KaojcgyglXuDvnDDjWSk2Waoq55V2hTUPjaEAYy612mDLvW7bJd1NjgPiFUWZsTxumg6WUUujxl43ewB7i5Ed97fvqITNJ7nYC9s/0zEiAehB2bkXbjbyHsdIeZ66sdyheo7Zz67Ohhbns6K2vzbzyy+DDbPf6lySv2sH38Dvx9L+ROFXhrhMEZ5YHOzysJa+6e7tD++Am3BukMGwA+/QmokXOjxmja28dfJ+d5uP+3QMST/Qc="
section
variable (resume batch : List (BitVec 32)) (main scan fail twin : BitVec 32)
    (rest : List (BitVec 32)) (extra : List Byte)
def image := packedImage resume batch (exits main scan) (body fail twin rest) extra
theorem body_length : (body fail twin rest).length = 161 + rest.length := by
  simp only [body,List.length_append,walk_length,show hitCode.length = 13 from rfl,
    List.length_cons,List.length_nil]
  omega
theorem size (space : resume.length+batch.length = 53) :
    (image resume batch main scan fail twin rest extra).byteSize =
      131400 + 4*rest.length + extra.length := by
  rw [image,packed_size _ _ _ _ _ space,body_length]; omega
theorem valid (space : resume.length+batch.length = 53)
    (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    (hb : 131400 + 4*rest.length + extra.length < MAX_PROGRAM_BYTES) :
    (image resume batch main scan fail twin rest extra).Valid ⟨2753⟩ layout69 := by
  apply packed_valid _ _ _ _ _ space he ha
  rw [body_length]; omega
theorem linked (space : resume.length+batch.length = 53) (hb : 725+rest.length < 2^32) :
    let im := image resume batch main scan fail twin rest extra
    (∀ {cl : Prop}, cl → Linked im cl) ∧ CodeAt im startPC [main] ∧ CodeAt im (scanPC+112) [scan] ∧
    CodeAt im outPC [fail] ∧ CodeAt im twinPC [twin] ∧ CodeAt im nextPC rest := by
  have len := body_length fail twin rest
  obtain ⟨ho,slots,again,_,sc,_,_,code,_⟩ :=
    packed_code resume batch (exits main scan) (body fail twin rest) extra space (by omega)
  have bd : 427+(signPost (exits main scan) (body fail twin rest)).length < 2^32 := by
    rw [post_length]; omega
  have jumps := offer_jumps _ _ extra (fallback_length resume batch space) bd
  refine ⟨fun cl => ⟨ho cl,CodeAt.sub code 0 144 (by omega),CodeAt.sub code 146 1 (by omega),
    CodeAt.sub code 144 1 (by omega),CodeAt.sub code 147 13 (by omega),again,
    CodeAt.sub slots 1 1 (by simp),CodeAt.sub slots 2 1 (by simp),fun s => (jumps s).2⟩,
    CodeAt.sub slots 0 1 (by simp),sc,CodeAt.sub code 145 1 (by omega),
    CodeAt.sub code 160 1 (by omega),?_⟩
  have a := CodeAt.sub code 161 rest.length (by omega)
  rw [show (body fail twin rest).drop 161 = rest from rfl,List.take_length] at a
  exact a
end
variable {im : Image} {s : MachineState}
proof_archive 1999 "pVVda9swFH3fr7gwKDYtJnayMTLykJY9bHRQWugeQjGKLNtqY8lI8uystL99V5Lz0ZA2WReTKBHSveece+6NKZlUrIL7pqrhsYYx/JIqe4LHFr+ec3PLKAyTJwiozBhuXeAyNcArqGHW3oUQZJuDSRx+AHwFGf4YA37i6e9CG9VQw6WAFiagZcUgiOZE2+XH9BKibgBZGGKs2l7TES4TqEMYu2g3htXaZtQQ4xPoSDNzdYGn4RQ0L8S3zjCRJbENAuMJzJd4ryS/GahG2A0XIZJ5eg9B4BlEOTO0TIkBR2yA0FS+wBSIITKKCPzmWUUky9I/TElEFOllVYVhfwD5Wb6qJTCr6R1gMEz4wfSSMmGYgqC0nC65eGAZktghqZhGKqefvoxeY+vpXrMCZRpCzenD1UXYK6CkxGWHc5ljeMfOR9mv+BAGXZznczJwmvmy7UpT0kgbogzKk67kmS9R86om0GguCqjpWg48sMagEQP6iAuilpaRvfkGAJ8feqT/QhkcGpBisYTZdsazilVSLaeqaCqshL4lC57ZzSmlTOsz1jHqrHmuzrB4LpRnwDpCTe8ZbbGjokgo8DuKoQ5puK6yYqZRYmh7J9Nm0z+yPqKBZL3TQXFyoIMw7J6CXrsesmrt6yMfEQtZMAsQ5S028m63UJzgfTg5OYHn5+f44+cRXkdShxrRH9n14AReazXkcNBMyPxYM70gv1ZnL7jeLe82yk9CSy7YjSGG9R71zvGeoVIUCgPBKrnX/B2e0ogltdPr7fHRxFcwwtERLPCA296q7GTVOgfK52dQPwVWdsbWJwXhArs0m49cvTCjLZhqYWbT3X21uxvQFdc6ZR03BzDnhC/2gkrw2Qz3N1066PJ89MKpqykWYPLI/plp0GGUWEutxvkWtYXEVnVBHLP+veHScnEMlZKb/2ZyBIv4FRYtzoPBSwJ/AQ=="
shrincs_block zeroBlock := symRun {} [0x00000513#32] stopPC 1
proof_archive 759 "vVLLTsMwELz3K/ZYhBXxBlXqhYobSBU9VlXkpNvGahIHe1PSnpC48Bccgd/qlzBuyuuAuJHIiTyzM9kdRzK2jgviJtO1F55SN0upR9emXGBjij3qVgHwEV59cuxlONg/PT/bo16HcG2eHkkUjYQrj3rydIhbgL+QtCJbQ7MD5iy3PKeoOTwAcxDQrQ0RYD+EP7slvjwOFRO4tU6bpwfSqtXfoF8Nsf/a9Pow2Ty/xsqvitu6jL2tyymt2dnL3KYLytLIi63gh47EmaXRuXKzdm0bGK2KkWjhyP3oAzxEsfqkCy6u7mI7i0uTf7Cb57eO7JKcaZPHri7/CDKUDQcAcxRs4c9kjkFXJl0E+reMj3H/e8aUrOCT6SW328J4H3NjBPEiV3DunsZhoAlpIQ3AJqJNGY5GVKoqtVZzVSCuIP/65yDv+gD5yHOYI5xVGB/5woQbnUp7vDoSp0tP3706OkkcLykzMshtEnzGGDRqTlXUnGGdYx2dhEdAji4mnXc="
shrincs_block indices := symRun {} (hitCode.take 8) pickPC 8
shrincs_block exchange := symRun {} ((hitCode.drop 8).take 3) (pickPC+32) 3
shrincs_block oneBased := symRun {} (hitCode.drop 11) (pickPC+44) 2
proof_archive 7574 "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"
set_option maxRecDepth 8000 in
theorem queue_run (hc : Linked im) {d : Plan} {U : Up} {F n j k : Nat} {h : HalfP} {c : Ctx}
    (a : Popped d U F n j h s) (up : UpOK U) (fa : F%8 = 0) (fl : MS_TAB_END+64 ≤ F)
    (fh : F+144 ≤ WDp.Dual.metaBase)
    (ask : ∀ v w, c.ask k 0 0 v w = wireHWots U.y U.tree U.lf 0 v w)
    (nz : 1 ≤ n) (hn : n < 2 ^ 32) (hj : j < 2 ^ 32) :
    Amt im s (offP c (test (Clipped.admitWord U.y) U.y U.cr) k h.l h.r h.q n j)
      (62 + 58*h.q.length + 13800*(j+1)) (After U F n j h s) := by
  obtain ⟨u,p,q,cur,mem,pq,xl,xr⟩ := a.source
  have main := packed_offers hc.offers (s := (s.setReg .x3 pickPC).setPC rootPC) rfl cur mem pq a.bounds a.row xl xr
    a.left a.right
    ⟨a.sl.align,a.sl.low,a.sl.high,a.sl.short,a.sl.values⟩
    ⟨a.sr.align,a.sr.low,a.sr.high,a.sr.short,a.sr.values⟩
    up (a.fix.placed (fun _ _ => rfl)) a.sp fa fl fh a.offers a.budget ask nz hn hj
  rw [← bind_pure (offP ..)]
  refine (Amt.steps (Q := After U F n j h s) (k1 := 1)
    (K := 61 + 58*h.q.length + 13800*(j+1)) (enter hc a.pc) le_rfl le_rfl
    (Amt.bind main (by clear * - j h; omega) ?_)).mono (by clear * - j h; omega) (fun _ _ _ _ _ h => h)
  intro t r κ m bound post
  obtain ⟨v,x,y,run,xy,le,hv⟩ := finish (s := s) hc post a.bounds a.sl.short a.sr.short
  refine (Amt.steps (k1 := y) (K := 0) run xy le_rfl (Amt.pure ?_)).mono
    (by omega) (fun _ _ _ _ _ h => h)
  rw [Nat.add_zero,Nat.add_zero,← Nat.add_assoc]
  exact ⟨hv.1,hv.2.1,hv.2.2⟩
set_option maxRecDepth 8000
/-- Only the root uses the WOTS query. The two recursive readers see
the unmodified HT oracle at every height, including shallow leaves. -/
theorem next_below (c : Ctx) (K y tr lf : Nat) (l : Tr) {k : Nat} (x : Nat) (lt : k < K) :
    nextP (upCtx c K y tr lf) l k x = nextP c l k x := by
  induction l generalizing k x with
  | tip n =>
    funext a
    cases a <;> simp only [nextP,tipP,upCtx,if_neg lt.ne]
  | join m n l r hl hr =>
    funext a
    cases a with
    | tip => rfl
    | join es a b st q =>
      rw [nextP,nextP,hl _ (by omega),hr _ (by omega)]
      simp only [askP,upCtx,if_neg lt.ne]
structure Job where
  d : WalkPlan
  U : Up
  ends : List (List Node)
  F : Nat
  m : Nat
  n : Nat
  l : Tr
  r : Tr
namespace Job
variable {J : Job} {s t u : MachineState} {n j : Nat} {h : HalfP} {im : Image}
proof_archive 19571 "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"
end Job
end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry
