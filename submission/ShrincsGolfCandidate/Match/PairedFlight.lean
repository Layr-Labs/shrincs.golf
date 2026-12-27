import ShrincsGolfCandidate.ProofArchive
import ShrincsGolfCandidate.Match.PairedCard
set_option debug.skipKernelTC true
set_option Elab.async false
set_option exponentiation.threshold 4096
-- 2026-12-19, Kasimir. Read the paired terminal weights into a deterministic proposal seed.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
open Lean
proof_archive 5596 "tVhbTxtHFH7nV5wEpd0NzgYbQgkCqogmUeRAojhpHxCEsT3GK+/FmV2v1w55qyL1rarUf9D/0Pf+FH5JzzkzsxdjLlVbHtjZmTn371zWottVMoNDkcLOHjxTSszA0Y/Ln393V/pyAIGIZCcV5xKcKQwhhx0+0w8kWwE4EqmH1/rg8CpWeIuXydAfpK/lILUb4SRAHvps0oWN7U2YuviHTKC8wYu+n5UXF7g1odlqbW+70HRvuFPw+25rG4Yu3daCFkXdTD0kFQtJot+3h0tvk0lDl20qvDdWUvTJfbNF51W8OyUu1ddW/XWz/rpdf21uwawm9Ce/jxET0EWh8ytirSVORT+BHBYNq553Ye6CcFeiOOrF4XiSim4gwcp7J8cJOEld0uXX32pPlDyYRBDC3j6roGQPnDBO/Uzas490VqFBlWg7p+2cwsevPgz01uB2zJUbCfjkIwivseElWtABQnn43+K8o1Gu3ak9VQMgLVoIG+iQcv8vQIcohJGy3Ac62B3tiOV4RTd1GK4Gkua9BRu1902LYPO+bQFu6bdg3YB2uSoH/yoc7/zz4S3x0J6+S0zuEoY61dTUm2u8/ElRPWhf9TDqFMgUNTRZamtKEds2sjWXcnup9AIrUo0jl1jO7Fp0q6zbLt+owrMDT24wGYlsMTVx0nI4ok5tqwh6sVPAotgpgFMywlt5rZx9iJJPE6HkNV4D57WfYD0REVbDtusN4qCvbKlIqVCksAYO/s1gf38fuTzEUgAPoHU6dU9bLuzu7oKDomnbhfVC7lvRG5FMI88JqMKRrMW8SKoyMy3TSZnv1EXZWZUrWnNDT6jastG6wZgltlxryGsfq3lWynqej5WGmz9AfXeRemsTLi5w/UCv7+1hNNOhxHo9eiemCALikYEMEmkAOGJ1Mzg9PcXHI4QEpuF5C0/D0bPxGAMdjg7iCL11dlYDkUsnJVNkQZaM3IX9UQmAZ+ocHGkUJwPejFM/jsqsCUXaG4JEvxnq7xv4di5TVORFhOQJTP10iDcvIIlDCVlDNxv9wvsfG+AsaNqA1WMvIB29SKQ/igAzpQH1nZF74hacMCoUg5FrObIQLAOysOVIKBVPwcmvhANe9T2Fce7HxsNt9nDObl2jvHuM/8wZYfEK8kMxBo0UAmCuEWLwwJEt6acV4AYaXxRfpAtFDhQVLbZJpUwDJdeo+OYbVOzylz8QnrRGHiIwHAKiD7zkk0of6gfsoRSXkcQFl0SrxMgmddnfeLE4zehQLSimKoqpumKaamb7E+dshgz4iOFNujafsrIzTbu5vo6g145lG6pFJuMag3rnpdoASqYTFWlob1ShbSr6Anizhfe2KbC0ntkSLkjp0I+oHz5trSyzRFDVYUc5f/3JIRSuJZ/XbjrTR8Kt3abo69scvD0KHuZ4G/YpdLgy3piXTtm3Trm40K6t1iucEan0LNQwkjpn1OPinvWa9Ze1OddaTItgVC9drRdlu1rwo1j0I9NuLtLSALyEslZ2SPMat3I9L0vP85DujiRV6iMREtdz5fdtI3CKdsCJHIiudxCHIbZk+6S9Q/gQ+fyZVeR2hLw4gy+//gpYqA4mShH/ZCx6KGRtDVCmzdVY9Rkq1Xpq6wDJN+Mztwd2SNUfrOGxN5cqxkpl6TIRTFiBt8JXTza9F0E89cIRXWbvMF8SbAYlMrqoL3lCkpZTsrJOrmFYFjzGYc0/ARbZg1jJQ+0UABxwfpA9zHkPnR/x8rPJPvJWA/XOZPBWKBFyBTk+aUA6G7MVrG5F6UZpYGeIWU1C4wgre7H+Vt9oGAlDP0qZK36XnE8CoaDZgEQMZMoJ6dESvriVlkp+16Wbvlb4nd648nuCYsD/P9JAyJEZws5OSZvqFkEHxyeabSz6LwlbjgaHwdtNsDIf7wWq2HOvokEMPbDAIhjwFnO9wMzDcDzHmCi4L/Ox7KWScjuahFL5Pe1JHljvG6Y60avt93qFzBRjIooZTwy4Nea2WlEzl7X8z/my7eHVru21ChgRmenh5LjVY+Y6bWjusxNyJMqTnp8g+ZtBrYpcqUlFAcMZbDnH9q2ccYxfwlY3ER5U64yFYdi1jM1zTgIMCpeI4W/5a9VfVpO7RT02CjDIxhMaoPXWlTx8L1WoA2giZ3sxgehQpsIj17/HQQPrk5JRbwbc9XcvzOkwQs0rlGXIs8pQdgP6BNqG0xQ2w8+E0y/36303t1iMp4kFEqdRz+M0XiluckGla4ScQy5XPD04BYly9RG3Fy+N+TcvxhlPU2aDUxIxqXz8jKSfLYpxrfqLGVaLceD3RCohMr+eVbZCWDcVI55KRRNZVLChyY5CF9HkDI8h4ouTcXUytB+EPBPldk6ioeYhTe2m1WZrTZ7LcY4lFmTWkXFnvZI4fmXmvCWFV+6CEv0d+k8w4iy0p0grVm3Mvvk2L2BkrL8LjFLU0I/QcIsnDNVn34DJAER7yceG7Ivgpe7ld6+w4cSEYxWrdrk1KLcGqJNPQD7eaT09sa7KdC6MJ8nQQLQSprOzF34u+56M+k20nwmY4+B2gpYmMMatHmeNwcnK3w=="
elab "initialPriceGrid " n:ident : command => do
  let A ← initialGrid
  Pair54.Split.proofTable n.getId (A.toList.map Array.toList)
initialPriceGrid lastProposal
theorem terminal_grid : lastProposal.length = 2 := by decide +kernel
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
-- 2026-12-19, Kasimir. Direct indexing and assembly of a proposed compact price matrix.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
open Ranked.Strip (firstSlot pairSlot c2)
open Lean
proof_archive 725 "bVJLTsMwEN33FA8hVTZNqxZYoKqNBBvEomsWUZFM4hArwS62I0LXXAFxIG7CSZgkbdJWLKLJzLzPeOxEptiIOH9Uic8wX+Lq5nqQUPFFerAV5lgJz8FEpRxyxFT4/fzihBwAjK2iurE+41G+PkMYhmCd2kXMOYbDIdjlU1ccz3gjvyn/l6+ODFaTV5Oo9ANNPy01rHnHMqzDvpU39W1d3WIEVmGxWJyM0Voap7wy2oFZcrkzpqide0OoFBY+kxpiNIMsnMSsoWZSvWT+iHgEvzwE5/LjxKGiyXoXJ60SBVGZGG05qN3QCvFMIkdM3bFwa60gWcrw840+NIoPycTSDhJDK6OhNELctINZ6UurcR6xaTANNF8ToqCbfaX1G/qIfB7VxdRYmkRpRKxRWOwVdnuY8rkezdatRwuvGvi8XyspdADs5SlMNqXL6LRBFeix4NTfjUW9gfO2jCmTuLcqwXsmrSTEW3v0GrvbB/06L6w/SKVM+oyehGvf0+AP"
namespace Grid
variable (M : Grid)
proof_archive 1040 "lVK7bgIxEOz5ik2DbCyhA6VASKRIl4IqJUrhu/MFyAWTs0mAOk0+IH+QL+NLsru+J0JEaU4+e3Z2dmZTk4EtUlOAcDCF0+e3hOkMVhnMhwX4pdmAA5M7A1EvRexWrxjqW+DxYD4MHA4UVGfPeLeLQSTnzM7rwgf2KLAnjH7bWW/SwK9hD0eoS4XNMjzfW5sTTw9KJoN4JhL4T5g2q8Ah7IdbjJ5u5ELjh6+x9tl4CG+E4aGop+qy3JaTS2z/Yg5sCcuSVEWjJZJ1Z5pNOZN8UWWpKCoVXRI0UbWffzX2FguXpmgsi+Hwbw2D7lXcyMpRVmLfsQFGt9sSrszIQZhXxApVJWgBWTWAGoD5shihWwAZ1Gi4w4j6fQSUB62QB05fP2g6iURc6K79Y249taeU+CwYLJEl5rzqTd1XeXWvD9U1k76uNuVIom36aKyaRZBV29ptqg2LSqXsfZJbWjEH6yvBN4s+H9KWNEvCbAhawwwtaG0tqyST1FElbMkkPHfkRleXxC11YR42qdljp3UYnBtezPDYxPML"
end Grid
def emptyRows := matrix 16 185
theorem last_key : serial true 28 0 0 = 184 := by decide +kernel
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
-- 2026-12-19, Kasimir. Read the paired one-owner laws and normalized active headers for proposals.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
open Lean
proof_archive 1991 "fVVNT9tAEL3zKwZXQus4MXFKCUUNUoKqUilUFRx6iELZxOtkib1O104CiGPVc1WpZ67t3+KXdPbD2KSEQ/DuzM7He292yXK5GOcLyaBPVxmspkyyLQAJh9BL0xiXOR3hpislvYFTmqOFjnO+ZGhU25BFEKc01OGkiHPx+z6mI/84TRIqwuKrbKem1GEHwhSzxSyHZJEDE7nkTNtfDYboiFKJxXkMXKDF6Tp1p4e/rlp01arXc4Ymh8kyohlT4TzC/vMpE+BIRqUDLEaHE8lU5I4+Xalll/58kU2BPPz4qdF8kDzUJwHI5WfK5Zs9/yxd+X0E7p/wydQ/puMp85WLheB58IkmzE9m5zyZxwyI7gXNCoDruhanZa5aBUjZ7uXlGRUzFvrn2NPcV82fMBoymRkIa34NyB5QFSRDIQU83P+RdQurbio+3P/VQmVxmgMRQEFp+vD9t6soIK2a8F43qFujuy1vpE+uGILMUdEExONROwW4UWEfQ18uxFMRU/w9ClgYx0IbA6spV4IODoUXPKpnw/BjdcCQWnJBRINr7qDIoezauku4F1RAY6jum8bxF9u67iOo79fbQz+hc4iw2QQ6R0A0DF9SMWHQeutqLykQJ26FANS2ygCJzAoV/FVwsoGNlWa2bGeAMmP1DrSN1i0jaWHdN9bAWJvDbXcghtsVEpcqX/NZCo1vCR6sBny4XYuAl8QsDS1LJimiJS9B6eBQrpgsqEDsbYQe4dmDC2FYGadYuHLL17OU2QgtJwy70UN+d4eTdwQHBit2BU2Dd71ugC5MTV3M07qgpnbOZAJkCVfV0V3C0REqGrTbtSs8vbOzoyJw2whM1LcFH8+A9DFIPTuYcJSmM8x/DbePXEw2odgor1BG6t0aaFRJ2MTqmPNdgc8K0DRHRAncOgpNkFBNa9+XMCleCpmaASJ9Hx/ggerZzoSrJkmd1bn0jRYIhtDGtWvYpM8PTiVMX6kNdxHKcdKMq0441GCCf1UaVeLleOW4so4Gf+J6LjmxGDhcuboOXm1cVWbYjMfSKLtvdJ1TweIno8jLydg8luUw2hlUUdUZjFDHJranvoH+BnYfQODCnrlOWcaybK36Cxfrv5prFb1I5W5toT+VLIGIyyz/uhAcHz0jcaDb6OCzgfSNbiBkYx7if5gZk8jD1j8="
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
-- 2026-12-19, Kasimir. Assemble packed active-law quotations and background prices without duplicate high states.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
open Ranked.Strip (c2 offsetOf top firstSlot pairSlot)
proof_archive 1769 "hVRNa9tAEL37V4wpCVo7VmM1SY1xDM2lBGxy6NE4ZSWt7I1lrbta+eNeCr0Wes6lhfZv+Zd0Zldy5JC2INBq5s3Mm6eZ5WGoxRruCrMqDPSvYf/5O+y/fKu/G9yBboosTsVLIBfeiEUCG6Vj8LTgGvpwo1TKwMvwiFA8FWS0aZizUbbb2NdFBrFqAKTCwBKZKMfmHE2J0sBBZjDpZ+3u1OGcOSzNHV5zONfWuVYql0aqLAevSaQY8BrQQXd/g4ZHUEdOEi2VJLkwdwnYPvePv/jZdv/4m07h2Q5PtaCyE3q1SQCO1EKsORgMwLvsBi3JGMK1MIXOCGZlTIQAb4QajfgmtxLyrcwhB2SQxWILm0rT/nUp25rKeCOfR0auxeSiRRHtoJW3zbTJJjZs2izBKwv2vDUMh0PoBj0GLdgw+2VZGbWCka8hYwxOT0/BC+7R3OkS11RthMYUGF26MAG6GHb41tKP1DKUmYiPeiDyme3/mDz1OkLPuW3PS6TOzYdUlWAGG5vyQf0jIQlakALPNOFxrEWeU7MrLvUha4gxu1rpri1dodfYR+UJjjyFpVJkEY6J0dwxenHSE5jh2S1GjVAqEjsOEXYDGpLSrOVsXrfPSvvc/qZ3WvOdr3k2w6HAHWDMX/KVCzr8Dm8j6BsJdZF2ggu1gOuhK7ign1u5rzBHZ0EUEfNAmPnkAScELb37jNkOubm1U+aRuAdRQaIHhtADMxcZvLlqcxBpLiAKgLe3NjLfCIGTMcao91rGVpMI4kMSGHPzn6VfcqPlFrrncHVZ7T8NPyrjIYMxTqWtX5cFwZbJq8n52cVZb8qqzaXcecWdsgwq+h59vg7YSeBC6bPTO9wtL1w5RzeLdyxG1yV5ukSIJmdHNwhxSYgLKS+t9rWLoiK4//qzSjr2E7xfcjviiK+BbbGx/6lQ9Etz18xJwCooeBeY6IfNyI4IrEsxxn4uMNTWSXD3nIC1EnwtNEdpo5IuDooLM1ybKk6WcQd0TKMvn0o+XX/+UsUy2bkm7fCluD92RvGNbEwT2ygHzy7++tnFiDWVFktc5Wgh4o80SIdJDXr0DHBkqFy4g1hEMhbQXgidibTxBw=="
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
-- 2026-12-19, Kasimir. Propose full, off-diagonal, and shared prices for one population slice.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
open Ranked.Strip (pairSlot)
proof_archive 1791 "jVTBjtowEL3zFbOHSjHZ0hKh3QqVSu2lWgnUSj0itHISZzEkduo4C+y5l35A/6Bftl/SGTtkF7LQJQcc+82bNzPPSUUGJZcpBDMYw1cjUwbBFJdTvqlwqSCBFF8ff/3BN6M3Fb7MuGX+D8YTuEkHplaQ6h5ALizc02a1EaKEGbj45iDmlYCgAtvy6SzD9Retc+L7VtuydpQZ8nHYwuQThgIE9/PZAFUaoOAQApkBhdqlUDACkSPve7a4YHNub1QqthS8uGjSZtxQ1ibny2koxYdwNtAmFZjlFFWi74U5KGE8cQpRkILH33/hyovaIBFMBwZ3g32WGHaUieRUbqPv1pYOmGNxhVzjfq0SrSpruFTiiYcCmf+3rFVUFFqdlTQ6LekWH5TkBkMMGScFeMKapjZZyjW1K/hsDN8NDFd3AkZsUPDStVASR9Ma+S5CifJN1Ap8TaivoRNb4Ji0HxU5D3czjTn45fbygYFUkPMYdTZVOQP6QG6/a6lc4Frs3DmV+9ACMnHOiRP4WUsUPoUgCqsQze6iIWgbhXDWklV1cY7M4TxSbBNRVU97XeNgL2I/dJfHj6lcz6M+6nA+9D83ngJb8HQGQa43NIPrfkD1Vfj4gYauXrsfMGMQsYbJA11BCPP63BF1WlKP5+OlkHdL69q82HfZA1bnAB6S5fzOo6KDs+ZbwfNaUMNLrkTuBiWRlaxBqtAc1FxaBo5oMoEhe8bRuKNsjOJA/VEY9WW4Yq0NEp+n17kUbaXcSRyO1VGB8X7/LQ+Hndq2vrBSV9JKvLDeaEdlEnD3EjA+AnasS1+8H7n2Logx2+4A/d8JPQeuXgN85Uw6UQAr3TEtfe6emTPpevjUEIfR6QEaYWujCNfDAWoj0B1LbsRtLgtJN7Bt2gii5vkIw+iKMsQ7SEUiU7wRa2GwuN4/"
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
-- 2026-12-19, Kasimir. Accumulate the one-sided linear and squared envelopes in Pascal order.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
proof_archive 2450 "lVVNcts2FN77FM87QrQ4UidNXE+dma46WWiTLjV2BxFAETQJMCAlS1530wN0eoHcpDfJSfrwAFIgpTgTe0Hj/X/v57OQOQjLn//oZAPJHu7gN2v5Eb7+9Q+LH3B3fwWQ0DuzXG8lWmetepHzJWNZzRvIdxoU3L+Hd7P9Wj1cQwr4TZcP11cCszTcdopXLSQrDPy7VYJB0kANLXA4wAsKz5L+9++oAvggMotZhMFaKtmBdkKevoSncM9V9nmug2BTcK0l5kT5qHSRLlmwqXcd5M6gNyYwySrLue1ri223Z7YO+AaBo5E32zsTlWMpbYeooSukhlFAtEdvCTvK9HlnOilQd9Lm2CnJKOJ+to/SVyYCI5tKbXgXAMEisivU9+3amleVMxvP9Ze5jkZa9si+jTlCvco2lUFgLfoFLMHEw8iNBQlKw/oOS3nwo/TiMojnMlJEoSvzLC0k9WMJs/DI1yXuWXL7KJlbpseS9U7Ge2S1ESo/QiLTklHRphJuR2t+wKj4iLIUl8a2pRQ0LFRhM+5h4TULkgZ/cFqdlvD17y9wSwaDxkfvXHTquIsYKZ+l2hZu/u+wM8MRdesyVZEdVbCNXF3M46gvSelA9r0por6Qpu+N34xCvdqb49Abuo2BInKSbUey7Wiuy9Fgp4OQ00Tuz8qskUYCsml5Fz0KNXhY2e2shqQyN84Jd3PXMGIcbsNCTwhnIJoV7y6xijsfsyNVzTurDvAGlrc/B5Q6oMSznSxwwm8ONy/M6Sv+ydHOKnP2o1UmdE/ySDq6kKB0EVp/AgVtBLlHh+D9PU7mogyMuoKIRwdrF1D4gMSJo6tyPwFjE+BicqBZiNF6TqySNv2JkSXOQMQTQC21vZUbowW3x7PGO8oQffuTj34CPzSIt/C2n8MrvXJq7tVj1E5x8IoE75XD+3CrsPQH1phWdcpoPzrOztpPTMS7D1rIg+v3SFkpLU8cIvGkI+Zf0HgWU9oA4HtpOa7p5nT8Wwz2EREm8aLg0MUoXVuo3PHGiQPw0vWcs5krhBEluCcbeSkkcXuhSiqemnBeUExlfSaFTOPr9CtxVisVoNi0Q0+TivmMKiJrfrIOc8dPTwTYDlePNc+uRfjB4rtrnAihfcUx1HfZOTTxO/5v2CvJn7x7dAbYUGNljUzUSPunomW5G9bmFn9/xUV2aT4dQciNEhLSJ2nx3+vV/w=="
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
-- 2026-12-19, Kasimir. Assemble the first directed price plate and normalize the distant rows.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
open Lean
proof_archive 1384 "nVRNb9pAEL3zKybqxQZjhRyqFIlIVRVVkXAVcUVImXrXsIq9NrvrBDhXPffSc67t3+KXdPbDQGlUVeWA1zNv38y8mTHjBTChDUoDUQZj+KgEiyGa0nGKz5qODVQgIQdGpv2X72SZwROdMzSxf8B4AncsVa0EVvcASm6gQWW0dWie15Kh2kIGR6pZgFWtgbp1DE9kKmoFESabZBeDkFDiZ15qmKYKArW/hea+FtLdeuRb50fYwO4AKFBxiHSX8XjiPMEHkbAmWLcif4QpaH8ZCsq/hS1MbgIaqHhbxjxLa8W4Aj246ovFRTxHcycZ31j44uKEW1neAi5PTEtvGp2YVt50FUxtA9HbvuqrwbK/HKz6q9g5rBbCqjAfr7hYrowTYtHpcNQPq7r1YqDWXHu9hNMgIEVBot/AJZgVlyf4CjfdW7TkvhPR9YDk6RSO8uEojo80EiYTeOd4DiK5prXJNnk+b9r1MVn7+5fAUddQ2wkizLvgxMltBrtDIb3/4rW9jna2qiN3mMCmfU2CPDASVnHTKmkxPUaLg+wJZc7/tjjdADr3a3sys0YqK0s158w36M184ctFpVAuud+cPzeGV43ZzupnHTZHumkZjbN0PRgdBsV6cj9H0VmgkQ9D+KEcjOKz2XL5Ot8wPxMKqZiMVscvs9XjN3/3RbGQk50PwKDi/uUHkSfUk8TnlBRI2SQE2r/8dAILKYzAEqL1Uchbmq/0Q11VKFn3tLbsILEr4hhkHXiNasPf/us3KGtk7sLDQ4na3Ku6qTWWXWR6oTmQWHEK+Yke8WmXKUiJkt9WwoDDRFmqqA+pqadUelphA++pd9tgiHu/AA=="
elab "initialCard " n:ident q:num : command => do
  let M ← initial q.getNat
  let L ← loadLaws true
  post n.getId (advance M L 1 1)
theorem final_index : serial false 28 0 0 = 64 := by decide +kernel
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
-- 2026-12-19, Kasimir. Evaluate the shared-residue joint prices before splitting the payment.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
proof_archive 2016 "pZVdbtswDMffewoGe7Gb1EiBbBgCdED3sKFAfIIgKBRbdpTYkifJ+ejzsAMMGHag3aQnGUU7jtw1Q4ahD1Ipkib/P0pJeQaqtokquYFAwxQ+KlWEEEjcPn/9EeJyrzU7QID/wa+frfEOHtJI1xJSdQVQcAtlbaFiQht3+Ga+QHOmNDAQEuZTObxdNL6Ned+YK2WEFUoaQE/ncEpBm6iqzQoCNtqHGKq5rbVsTq5SrHyp7Op+m0MQY5mftUix8ATSY+lB1uzg+dt3f3X1Yzq25ZrlHBLIsBEBdx9AZBBHxjJtwa64hAzNY+CF4Z136tKKkL5vKiY/Md37vgEJJXhVTCFm9pxiW3dQMqvFHiZvISiHt2GrHHXtZOr4xJEGeVTRZVi56ID4RJpJrI4ShFHJKmpqjU2RN3RaxVRb0/HG9RxHGbZgkNQeAjFch7DpMCWqlrZBVXoEPeKugnFrdBFr8r6dUmQvBBrnku1xExRqx7HHYDVfLwY3q/l4MQivKSiEddiGkDrbqFSpyHACmX2QKd+7SkPqQKud6wCXyHA7aMsNKNuw8kZmS7iYMAV/ActejCtzxiPxGDrO7XHeP0Z50OF07MRCkH3ck7eXsy54RtHZ3JNhMehQBcvR4c8UZR+ZFvmKsuRdliUc2iyNC8aWSjqf/sQEcWRVzvFauGGxNC4YG3qhhKuNH8K7a1eyQ3FNn3U7NJOxvFl2ZnnDugJahXC5HHrgdRIi6Q46ZiHsJedWyNz0yM9wO2M7869DwDm9Ts0oxeDFeqATVZhzpBHTaEegCrbElwVmPiYvg0vQXm1eFSJhlrtM4xPxelT9ZWi8qXVVd8BrqHrAaXC/1CLZwAy7QRVhR0Jv8X1BoU8Dh4Yusi0QlxcUMH0I+VXrY1on8xortF98O0ZPLzWT/u8Jyfp4VtbjaB9rNmfHv9Ii4b4izcP4RIpgb04RTPCqmv8/vfT1/gTjhVOal+7dFCUrHgV5T+EY9x7/7mAyoRt7gJQnIuUw3HAteXH1Gw=="
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
-- 2026-12-19, Kasimir. Split the joint payment, taking the maximum over the opposite profiles.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
open Lean
proof_archive 1208 "hVRLbtswEN3nFJNFAdIfNQm6aAy4QNFFEcD2BQwvaGlk05Eomx/LTtFdNz1Ab9CT5SQdfpwqToLAgCUOh+89zrxRgSVoIQ0WwKYwgqmwHJg4SAP3kMNeVA4p/PjrD4fR+AJg6yxM4SmBxYwhrLAb5xcFAS9lQv2uZUGwE3qdiNbQ6+x/VEFNQImD6aY1Jx3hQbRwV2TaKSgaElARUeGDs2w3VMN6mKdgU5aojd9hX7UWx0wLtUL4xLNabKGk8xLGX6BGtFKtDKmdAJMfb4hUfqD/qKNIaDXds3GB3UuiaNloQpAK5qM1ytXaGphkehFVxW0mBofBA/dJlVhiFTJAnVIisvOYbks1yHausVR5QgUBB3gAVvdzDqWoDPJ0RJZ0YjyGK7BrVJA3iuQ7TLuedfO2qCdhy8Fx0J4Lq7tpUdz+hbgN/ZZwhJY69UJcErh/W+AJeKtljh58KxRWgV4Ssm+LAUuN6eQDMBa7Ob/pmb5dXPK5sHeqwIOvU3dJyhaXZ1T5WuhV4Krpvsz19jzSd/JOrY3W9yt2fdWX5IV7PAZ1oSG0NoSGkSx2p6agr1DVtEiVjWw9x2HP+bsMmw5DqOoZQyixepWBbuECg0brtPKQYcpaadffNBaSev/utMXnazPlDR+Hz49Wx/Mq2Ot69PmZ1esUvR2qjtv8Th7teOuH85kRySiqTyWEx99/YZrtol9OnP5j4UdylgYxKUiX/UFxf9GY/vPiHw=="
elab "produceCard " src:ident dst:ident q:num r:num init:num p:num m:num : command => do
  let L ← loadLaws (r.getNat == 1)
  let name := (← getCurrNamespace) ++ src.getId
  let M : Grid := ⟨q.getNat,!L.r,init.getNat == 1,false,← loadGrid name⟩
  let N := advance M L p.getNat m.getNat
  post dst.getId (withCredits M L N)
theorem final_share : shareIndex 7 7 = 27 := by decide +kernel
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
-- 2026-12-19, Kasimir. One check suffices for the front average across both orders.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 550000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
proof_archive 1236 "jZPBSsNAEIbvPsUcW1iCZ0EEWy0iBVGoB5GyJrNmNd1NdzaVIIJH38KrPoF3H6VP4mSTVk1bbZLD7OzMP9/uTHyK1uEEZui0Ko+dNR4eh7AHPemSJ3gcwSUvLlJEz6s+2wMnE43GP+0APx2KOZ/YP395BiWgo4LGMJrCZTcKu70U43sYsY9s4WKEXX4V7IN3BXZrmTurOWuvle6R/MDZIm9n/8plfutxJbl218V3oQ+dIbsI3Qyh320paMK1xc+rjVY5nOS+XBt9FHZa4bnUjlbCZZadhY11x+LoYRQHcCUzJhgxPvdhH25KFnWotEGYv77xdzAWi2/++r40OOzzA/hOnQUNd6ACDOlJLsGarISrgCO+G1SbIpcGM3FobRaF2mOcjisoodU4OMS04GtNRHWuUywFt8ejCPIAsTVJHXYNBWlzC818qBbQBpxlwwWl0mFysSVTBdOz5JdUDU8Nt0oVxu0X0gagH0MkTszM6hijY0m+mS4hiZDoTzZK7YP5D6iW24ZoMZaN7kZBDtlWLszt+r6uCofx366biyEPRSrrvxoi5p5rz54iz0Jc1fjm6v644wVb+Nd2vgA="
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. One packed Pascal update when adjacent digits cannot carry.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 450000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
proof_archive 1389 "lVTNjtMwEL73KeayUtxGu+yp0kJ5BF4AFSsbO42DG4f8sogDB4TgxoU34Mn6JMyMEyfbViByyTgez3zfN5+jdAaNNamGqAcDD3D6+kvAww56uIPHpFTvDNxwsFKYWiVNmlifRln3sIHtmrfbXLtaHzlXVq7BpBfwipeU+fgESqdGadi813WpbTjQVNa0Mmkh6mAICFaAT7fZrgfYQXfDZahXNHAscEHvddTdLfY4FsI3xBIINuVKEqtEoczypBDLumHzohQ99QBv3yTt7dEpmSgllenjs/U+tJMj7dqUh0A2UX1Sppoyn/GNcoyu0fQKToJErIjwlFGXS+4BL2EN0mInBkogj52l9tLqrEWQMkyMM2hHf5Auk7aFPP6ka0fU9oGBt4AnMFvGoyMSp+9foEDYJh6NhXnF5t6rPH0pznj169FZo+kiQycWLvQfmOjszJmsKVWXtsaVCGgwbY6fPgNhh91rbtCYYwWutE9+gBOtuHKDpAUHrtRBA4z9KFnH3A0zRoS18SbZrntBI+7KzFk1SvOSJx6Plvmn6nvG2nRpithNPgGmtoSJN3jKLEF8+vYTJozjrOiF5WM8HGVdieLmBZaBHKMI0bmjPiRCzHSWJiQoODdzmXkm2ZWGhGXCeMUgB9P+zSKnH7//zyTTf2qcg4DJJaGEOS9hgkPGEfHGeDsWTqbMC+3y4tZqEU+X6NkFohvfaJvxPEkv/TFJW5h+BuEGsbRWyzqzYvUH"
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. The packed polynomial product gives the exact urn sum in each window.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 510000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
theorem pascal_zero (v : ℕ) : slice (v*pascal) 0 = slice v 0 := by
  simp only [slice,pow_zero,Nat.div_one]
  rw [show v*pascal = v+band*(7*v) by unfold pascal; ring,Nat.add_mul_mod_self_left]
section
variable {v m t : ℕ} (H : ∀ i ≤ m, slice v i ≤ t) (E : 8^m*t < band)
include E
theorem bounded_pascal (d : ℕ) (e : d < m) (i : ℕ) (hi : i < m)
    (ih : ∀ j ≤ m, slice (v*pascal^d) j ≤ 8^d*t) :
    slice (v*pascal^d) (i+1) + 7*slice (v*pascal^d) i < band := by
  have K : 8^(d+1)*t ≤ 8^m*t :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) e)
  rw [pow_succ] at K
  have A := ih i hi.le
  have B := ih (i+1) hi
  rw [Nat.mul_right_comm] at K
  omega
include H
proof_archive 1054 "hVPLbtswELznK+ZWKRaC5lQjhQO0QOuc+gOFI9AiI60hkYZI2XHQQw9F0d566R/0y/wlXZKyLT+KHiRod8nZ2Z2Rq5RpVYOlWas2n5tOSyQSd9h++50iUfwlsf35B03qkz++YhHDDLamQiFZXS+FLUT9KNO+Nn6U1w53E8w3VwBp2RWOjGagNbmKU1/wolqDyT0sNUsBo+sNPjOF3Oezpqtzo1XGT87fM3SWdImHcNN2RcFIVPF1TgCVWClMfTvOJfMNTKNKkYYaacd9FqgWIWzXsUvAiKyz7fdf8A2FtabI9tUxZPZJuBtfaqmsXF6YpkEy9mOOZwGuEFZZRu+nGswVor5faBMGm/XpwJj5TvH6lDBi0KMFJnQRT1JJDjlXk6dOhxFf+YUGBZXM4zF84FUprh7aYJoe8XgXmdA5k1B+H8sJjW7T3Rp3JN2Rd7pWe+fQkXdodHBPuHvBNIzN7wk+0rOSNx7mDZJ4bpUiIF6wUqm0akVNL94adO6sndZDR83eon2qL9vo/97wkbeEkLLP9Ns4kSTOs5flH6oMFFmc7x5Ihn/kw8mVtNfQk7aVWfs9j24nQSXe+O5c5v+IoNzhqs8NxY5A6lkUbj9dsHqO/Oov"
end
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Check digit bounds once and use a shifted polynomial product for the inner mean.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Fixed (all all_true)
proof_archive 1486 "dVQ9b9swEN39K24yxEA1kLRAg6DyEDQdO3QNHIIWqZAAKboSLcedOhRFu3XpP+gv8y/pHakPq0lhwJbJu3v33ruTVBWIcCtqCVkHBm7g9O03g5tiAfBRhJWNN/TUalOFT+ZRB+jSidtbeH39Bgxjfch+C1tKuGSLoJVvlOuLc/V5Xn8ApbMCWmtKFZ9vCtgeEbvUon5UlLNeryFDmAuCWS6XkF094N9XlwwTOYY2B7gndIIJB893/sCxE+5rhbDceZnP+6dTaToKzCkYeWyoTmUXEuUIulGt9hZ5u0mPqAZmPWOaDrAOXINjsUKjhDxSdjfTU1ibgoWU4Ci12tfEfx2Lby3ynWTBwlMnbhK0FZWa1c40PiVIOi0gNHuFkIgIcPrxFRFOP/+Ay89kpoOz6qPspg6Nx3ttemFP339NFpJKWnQK7igB6XCCAp1Y2YCylyX3FUcm2jCMVk+iDAM7rLByO7ibUeGt+aLOlYbrBwcXs+7eJa2HJqkv9IyX3rnNCILwETl+h9QSuUyReNoqW0FGdWhyMgRhLCo0+ElJdI1j0WLgEaQqjVQsWXowtUSLo+4G5MzX0g87Ei0cHMYwhs3jxI7m9IjDwg1L1E0ztBNtKSxmsnmhPlM24gBvpzFh2IqZZiN1GZft30Zjfs9iuCvgg3lScrVv6mdFR7Vbg5752h7hPqXnxJd2yASV33pvV2k64jDkk9d53//wSEakGWp31gT8rdVTwOkp1rG5MyDcC7rKppdHx/LZGA6uo2aq4UQgi4tB1PTqiqW/abhcIqRXl+OwkI5UlqdPtBjHaUd3L3pMrqj3/lCfvfrI32wu6WRFX+1FL0aoyQjcqkY8qv+ZQCPfJ+WjyXmflPdsNou/"
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Use weighted binomial sums and ignore anonymous order counts beyond the cutoff.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 490000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Fixed (roll urn)
open Pair54.Flow (force)
proof_archive 2105 "rVXNbtQwEL73KeaYiGi15R9EK/GjigNCFdeqRN7ESawm9uI43Sy0EgeE4IrEmQsHeALuPMo+CTPj/G0plAOX3bE9nvm+mW8csVhYeQoPK9NoB/f34NDKTLWwef8JNu8+76Qyg5VUeQFBBRru02YIQeOt3i3EmzsA1pQlBM+Fm4k0Re/dELJGg4K9fTwFoJOq6VzYOBTK3ro5OyjNapYUxtQSr6nQeyzNCipv1s2CD0LOrcIdV0hjZeWxxfLVVfA6EuTUwB6kVlDsBpdzYr1YI8BaVUswulzDEXtHB6qV6YxYYYaI7tC/322sjmW7FDrtNhIjsyx6pk7l7IVIVdvxoRsDeSwLrTtGvYmV6M3X0poYvY6pmlk50OTcidG5hTcZ5Nv0ziEQVJ2BfkHWh7fgYPPxK+gIMgjUNRci8dxbWBEGxXUQeM5d6pe5j/Z7Wf5UAoIrW5E4qJuqw4nwufsOCocCwFhgV3BU4EaANkUV0NRK51DJKrZC53KGmQoXHrPsGq0yY6unLL4MKXmRktaYnYZ9uBux2Y5EN1++6ajdfPmOdLrVHFcc0ZnHRmkILAZ7ZEwZbscNhgqympFGSr5nZ9y7RSnhHmuTwyoOG3IVgzoRpXxiVlS2wCttl0zi3xL57grhQg0PbU0QDot3RPRmRHTuOzmtQ0ZS7mhYjIocRSJrtvt+YVLZOlBEQdR0iNbPH9M++ggR340o7ywTJWs1draRkcpi3pieGRtRRchHORl1JSE1ZDjEh1YlMuqn8ZjLUi9L5dhiQMXwDgArYaLpgNFfWi0I8v4snpxx8bnI8y4k+HL3civwCDPGLDZTyVyE4SUjjPlrF6XYugF2L+XAe/EiTqxZYp8LfJLm8ACuv1Qk6KWplVOnyq1DiMNZva4qDkGj639JdmbplNEHUm4pb3yttrVNEzfIaXgpb4AOe2ndQekHowhQTz4Lo/lzkvyf04zv3n96zSeKxTd8p2+XsYncft85Q0r981Rv42K8nU9nx1f1wvSMhK+eI4Yx9sYiABqoRp9oqolf90NFgh18B51H/QBbKC4+2X0//oYwvwJjcHJhLx9xd932MHMELrTRawxWD3uXvOD9vWjwvpTMxD6ZftO4ZTwpvwA="
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Packed averages of quoted and distant prices agree with both nested means.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
open Pair54.Flow (force)
open Pair54.Row.Live.High.Up (fetch)
variable (M : Card)
proof_archive 1996 "lVXNbhMxEL7nKeaEdqXVqgUkUCGVWmgvEEBcqyjyru3EZLPe2N789Mwr8CzceRSehBnbu81PK9JLMrZnPPN983mWCwmqtooLSArgcAF/f/5KIZmj9c0IqTa4UN32xXAAILUp0XuUq5qLzVcJc1ApyLaGHzC8RAeASjhYoTdI4coZJOFvlHPmGBRwN07R98y7lrrmeGIdMw4S5q4ZrldwlvpTwNiQ7gtzuW0LdF2GBeMc5rlV9wLTh/wLzI8XLhpWOlzgLcDTgZsJbcQiwpyI5UlIfXrC6LmhAIQJQ3BMVQR+pcQaijTuI9RiOzgJ+CFxRMOMrQTcYO7u3piMQDkC1fOS7PF1Bi7tcwO5i40D5xdWLRrQdbWFO7ozwxODvGSf1Urk3xlXm9xTi4RkqywkGA/24gL4jCBnN48GRrLRpNCSWWH74t6/u9y9jAqfONOKzFuSVVZQ0J/fYGSFhlnDHfJg2FRM7oXRWbdAf+vGA95L9ZYZSCzSdatqeImUnqRbz5yXTlEJlI5UxrpOQi9eQHfSq+tYZignEmDQZtKro3d8S5tGt06ATaM2onOnG4m12/5oX5uIy8vzWdD2hErM2COt7ubs5XLUZ4wNrRHLiXIii3xQmyM+Mq+1rnIWvKibXjJNpUh0Xn2zbghQP/s3N/ZbbS11xUNdsbvdEJgaOPc2axqsiRu2nvhtv6lqZzQ+hZnrr0ZQmZKTRltIrmqeB5dZfo7Pewt6IaYsTUPaqC/8fdDQB43NR6bdDtcSbcKHZvkwIS7gaqHb2vlnjQ9yHgDuzCUvFi8vCa9xdBHnDVPmk9hiN1ycTkVHjC1ZJT7qdR2iF20Fr6DEqLVQ0xm8gXJHW37ypOlO5deqqvY18v9in5Oy11B6qE/iLAr0BNr2hOnppjAJ5DMEuxaNo6TLVjvBw1nqDzuFxnE2f0ysdN+jE8kDIsMn6GZItjsfk4cvwQgmHmkWqhgfACaqj17kkxh9Y+whvvj4TgVGlzwFYr/+OC1GsVnjwT8="
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. After compression, anonymous prices ignore the order split of a large group.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 470000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
variable (M : Card)
proof_archive 936 "rVLBTgIxFLz7FXOE2BDiyaiYqJFwwR8wZLMsb2nNbitt1104+wuevepv8SW+FhEQNSZ6e30zb15nWi/JWCrhTGUzSkrSFVoOHifoK42jNhfDzgpF6Pf4GFmR1MN4fgDYLHXkMEStvMTy+WUmrJDiYvn8yugKtDg7PYfNiwP/vrPSKje2TDLj/KelrZzrS2MKLjNM+LB8fOK7sBrWcwM1lWgNO0o7NaGrIBI0cvBAe3O1GrcbRkKzETeV9tZAQ2o0kA13ZPpAuI5mZ5XxNHnXYi9aNOwjGt+HugFa7wLySlPjscBdPEbVAase4wz6cLFiwpQ0TSOBmjTzwcSDojpxaUlItnayDgbtjrepdl+yulssNy9LFnWqvIfRxRy3rqb7YFmMp+J6tJf7WBVFyH2T+u+ivgxz7ruYA/qbmPPUsshuvlu9PwYbCf3V55Wm1jurQmC9z8hHlCe9qID/fZadh2GfQjbiJvWdBVmTFCT6ox/f7g0="
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Evaluate both common quotes with compact background sums.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 510000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
open Pair54.Flow (force)
open Ranked.Strip (cost cell firstSlot billA)
variable (M : Card) (r : Bool) (V : Sheet)
proof_archive 1839 "rVTBbtQwEL3vV8wxEVFUOACqtJUoqCcWoVbigqrISSatWcfetR3a3TO/wLdw51P4EmZsJ9lVW+DAYTf2ePw8b+bNtNhBLRxeIEKmoYEWTuHXt+85ZGtafbTYyXva7CezA0/rC6nhBe06Wp8bo3I4XS4AFHoYaAmrUmonW3xrnAe+0jE2ebBzabGBrDdefkV27gYNFSzP0gtm46XRHJEFDUNOtwCy7SCbNVky1GhvdgTaCeUwnwx+NKxhT7cg+yB8WSskjNf5wt+isdiPZCvcPmB4SP5JliGYVTnmjOJZl07u8dk+DwD8eOS7DK5dcGILn7BHlq1KZwbbIJvzsrk1xiF0nEKod3TLyX4DRqsdfE7vFDWlrGiMbinwSnosEjnaFhGs6lEPxXYwPhjp3WuG2ijp6fvzB9g7+DwXhXz4XOO9h1vOPR/HzHNuLBUkG7TsjO2rhou4msuYF0c4RSAa6lMpYW8w3K4CYUKpd2B6vBH59aIltSnTCPUf5UYXsI2Sm4uix1qMToIKJWegA4WeS6VAJnWyb2ONc+zBKe4HBa9YkhvjKO0BOmM0l8evz/N0rzaDDoE4IojvzJ2G51GECYSXoiUBxJDdgYSjxU8ankBFT6ieUf+hcXoiF6MIHFLj/PVicCPHS6HX2JZX3spNGWoe2DZICfoUqn/CkVrnr5TxdBSVT59gzEcggmJ8ATW/MCYgZg3EmDeo8+lGDDo2LIkv4Z6k84NGfsmWB3n03DwxU0FinRKey/3lceXApfBTFmJXLs8Il7ROPTmVKUVBfc1+mrkceLihnhercgua+j+6thEOYCM0KkoiR8IHHCmhrMqpBywlVh/PjWlSMYswpp4kkmZRoMtI4R1gARJACIqt07SJx+OQoYC49wP/45nDeMV7Ukp5KVp5XwbW3OcpM+OSmPNyJPPHGRVCTfUNM4tDLCgAK+i/QeeKeTIXY7s9mEQ1N+sqTJdq0u2jhwXv3hRJfYch0+/6mPDhAA1/wvbFPB3SqLSdWvwG"
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. An inverse scan rule to share the terminal table across all loads.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Pair54.Flow (force)
open Fixed (all all_true)
open Ranked.Strip (cycles)
proof_archive 1753 "jVTBbtQwEL3zFXOqEm26ansqiAWVUw8IVYVbVUXexKmtTe3dxNvNplTigBBwROJcCSEBX8CdT9kvYWYcp2lpJS7ReGY84/fmTZyStpLnIMoytTO4NPAENu+/XsHl3Fuw+fAFXlhbXkGkyPXxHWh4CiaBORoTcNVSxhjACmDQ5z3wZALT9SMAbfJl5rQ1GFxpp9D1FlpZWZg8g6oo+VwvswzjWqETHQCZEuZMQhSKbm3hx8RdcU6pVnCCF6JiiRdBaaqn0Iqma7Dn8kzEcaLw8s351N/Dnq5Dna2zUqa6KOCyQgge5qWAJrDAkBuEy5k1VCAQK9dpYPPpOwgk5AdEFb6sEGUtma4GTztxT0EmarqK1p/foMSF5JqYQhmvhBvLRUqMpLZI8TlMTkR+PJDLpcyPirlvrc/ncOKUrgmPbETmYHP98578BJFT9ub6V4+4zoThQS/6QQ+QOzTfyNpdcad+3jNoIUtownYlc1ggDexisK6zb5RAPTjJ3RXD0hS2zDkBT2I+L9ed8lgpDoEbUBRjlNZg/CSzJk+RIu1kQiinCFMu2BR5Hsx6OSXzpb6Q42OR62Zc2CqjzFMQDovC5vM3KjwvtfOjqGShjQzSJx0JHA/paOBqQDV3XEhtRq7nKdPkYSi2+3HUyq5AjCKzLeJRxlJZQFBicqM71dB04J633Ori6yqYlsLMgIKhx87I/Fsfi6PMEyqTdntGbXJZQGVXr2k+Ec36iNo2PMbhqpN0aT64fHuP+TGGqtAgvDBxBOja94LkJY3MaDfuOMRU5h4YPTvbjkJMDnnMKnMlEiIB2q6cCyjjXrX46GMpci/QBx7dLWvAF7TXFVX6bKDmBPZxp2fjWrdy1A5kjHe67lGIxl2FWd86hqj124OWIv9sXOiqdjwGf48ihiOhB4b29mk9+k7DzeDfwiEdSQIcUt1PwK+z/zmgjuP/2o6H9uAwrEA4hF/Swa3ehxCxuvzzB1yNdnuVxf1veJA6are9MWn7RG58wNnc6uhWq4O+leew73W3k9+Bo34b/EyJy8Evf+wqYWpE9hc="
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Verify both signs in each scan to reuse the expensive cross terms.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
variable (M N : Card) (V : Sheet) (i j : Fin 2)
proof_archive 658 "fZJNTsMwEIX3OcVboVSKLMGyUpEAddmsEJuqilxnQkLT2LGdlnIx9pyMcX5aihDKZsbjN/Pmc3IqoEppX8lhjmdyHvMFiq7BDh9QWNxHQE0eRp4QF3znUet6Fi6l0ottTYhXoqilRyosXlDhDcUgniFORdtpT/nVMXcM3QpZO8LNTZ9421HkS9KW9pOhrDOGLI90ck8PW33oZ01u02FYb2V74p5V460ebZecu2pvoJv6hPWoSYLPjNrEKZ6Tyb5ldvWN8mSwnaTiUNExCwYuxU2UB2raeReGOyUbXr7tAfxh8LJWUGR6h5h4qaBYYCVaxlRyzsK+4yjjWmAyu4LOW4GFvf2nktSO766E051VNCIeZGco0hgGECzy4F+QDOelZATLaY2GX6r8scP4AmfU5n+swaWQTc5xFlxswL/FkjX2iDVtOFDSMZmCo69P0LtUXBe3nE7xXfQN"
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Check shared-group quotes from the same packed background means.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 470000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
open Pair54.Flow (force)
open Ranked.Strip (cost cell pairSlot billB)
open Fixed (all)
variable (M N : Card) (V : Sheet) (i j : Fin 2)
proof_archive 858 "jVLBauMwEL3nK97RBiPYHgvpoYWetmFJoJelBNkaEzWylMpymua8v7A/uF+yM7LdtIWFPdieGc97em80hlr0Ox3J3DudUHg0MLjGn1+/SxR7OI5/RGrtidMeidN763FV4nq5ABwlxPDKCQ7axo0LCR571dszwY2fvWpt7BOn+Tuhjsy01n5PRt0F63uhaAcPjS2WN3hQXLOG7gIj5dxWu56yOD0x7P7JUAvDSifVDQ7FTHVrnWOqTFF+KadcrkumFpw2BsXEvUnRHlQjOlYqsruiIUY8ZlXfxH2JowDxf5CrEbIrF4Znf4ihtY5kyjy/tU4025DZn1nW8oa52xAbQvGubQ4+TbrEucxQP4I+wfqhvgQr9QJfohnbzdwOvkRPLou2eM4/RXK+jw9bsmIr46KISO5YpB2FSN1sZ0sv7OhBze4EIITLadc2DXdnFXLUo7CHQaRKE/uv38Tz4OmU5jlwobfdAcG7N/yciKsPdNV3eyS11saeVPbNIqppTnPI3iXMZi9+qmdenzSS1LwNt9VlM6T9somSjUq3Hfmhyi8du3dyfp6YPbZu8Rc="
open Ranked.Strip (cycles)
def parallel :=
  all 3 fun a => all (3-a) fun b => all (3-a-b) fun z =>
    all (cycles N.r (a+1)) fun x => all (cycles N.r (b+1)) fun y =>
      all (N.q-(a+1)-(b+1)-z+1) fun c =>
        let k : Prefix := ⟨a+1,x⟩
        let l : Prefix := ⟨b+1,y⟩
        Nat.ble (M.profile N V i j k l z c) (N.pairCost i j k l z c)
theorem parallel_ok (h : M.parallel N V i j = true) :
    N.testGroup V M.source i j = true := by
  rw [parallel,profile_eq] at h
  exact h
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Split large kernel reductions into smaller intervals of active sizes.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 410000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Pair54.Flow (force)
open Ranked.Strip (cycles)
open Fixed (all all_true)
def rowAt (q : ℕ) (r : Bool) (t : Test) (n : ℕ) :=
  let m := Nat.add (Nat.sub q n) 1
  cond (Nat.ble n 8)
    (all (Nat.add n 1) fun a => force (Nat.sub n a) fun z =>
      all (cycles r a) fun x => all m (t ⟨a,x⟩ z))
    (all m (t blank n))
def part (q : ℕ) (r : Bool) (t : Test) (a b : ℕ) :=
  all (Nat.sub b a) fun i => force (Nat.add a i) (rowAt q r t)
variable {q a b c : ℕ} {r : Bool} {t : Test}
proof_archive 758 "bVK7UsMwEOzzFVvak5CBNkNg6FIwFLSZjOesyJEgkRxZebijYqBl+AT+gZ5PyZdwsmNjIC40J93e7d6evZLWyRVycj7RWYZRD/yFK9Zw8CCkGMO7jcTh+R2HlyeYAb8eXj9g+OmNz0vGhMjZ3U1TZ5qq0RhpyV0LvcphzbLENLQf3OqtHN7TXO+HmXVCJnI9uCM/pPm8CYtNyuGMi4U1BXcT3jq+fX1CG+8sFNMogkor1Yq2EpNASMtlUpErRIWyO5gzCir5TEvYlVxQXJW4HaYVgPoRY2IWbVrIDOQxqXByT6KOj8S95i1Q2UdkGwMNpTG+CqTU1zGilqsT9nzX8gerDSKF0WnLuXDxO5dCtLkTuxJ/XXcy00a2+x2ucldprX0TQe51wri0TAQVsoAyTFittDa6nrJT35puWg+62QVnO4Mr0Q5cCDJGzpOALv4NfY5o3b+If4ar8Mfkn6Eoz/k3qp1vVxLcP6lIcaqrSPe+AQ=="
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Use packed one-sided shifts and weighted shared values for each joint profile.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 440000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
open Pair54.Flow (force)
variable (M : Card) (s t : Fin 2)
proof_archive 1746 "jVVLbtswEN37FLOUAEIoUKAFDCiL5rNqiiLorjAMRhxZtPVxRMpOsu4Vepbue5SepDMUJdG2GnRjUZrfm/dmaIU5VM0B1SddlhBloGAJf378jCHa0elri7l+ppft8HmZLgBMJku8aY41RF+kTaquhPeQkdsR9aaAj5BB3tWgIb2CvGkz7P2kUrAFTX73ia6NVngnWzBUcxfHC1tg02I1wVnj078RLQkGwH0ygTfAvjtI+wx3iFwn5wqxNy1TeHyhQAKHzxa23Iqu9tDU5Qt8H1MJ1waVF5/1AZMHqfRz4vrgb74TPo5N8MtQVThk8oCt3KBQrTyy1T1NoXMrOPgV22a1UMS+KWSL6pvUJTdYhqQrYjCkPWtqRS0bK1vLvfWh1LgFjtTwLna1o1l9VKCPmguPAxEmVE6FN4B5HYI2hoTslYJ1nZ1Wi8nGeAc9MmnQQEE5fXf07fevUJspvSgE87DOZWlwUorLCE/6isILOsNtn/GcptRN55qnc47EEdbJoMAlHPHUNZYeB41HsZe6vW6MHfDZtnNA2uMcerb2mG8H1G4mxhfyMjackH5Bz4QItuN/FzOa1+pC+3ED3yh5or1fwj4fe6Vgjri3l+JnTv6B5QtaT1fQSxCdTuR9gFy4MpP4zNleGkMvENVQQQgZHmS9Q5VcN7S8jIFHgfOkV4SlRAs5f525WLx5c262fT/efOjN85SQz3APjhfiYZLqw3SMclpmiDb0y2vptnq0jTl6J1M2e3/Dmu6R+i0To18xhtxHQhCymQshBnzIJrwEPIluCs559NIPPHOTg0sKUpvS3b6m6fj2J2s8ms8u4Z2jLhgCn1KE/wPiZCZFn3ZdYd0JV0v0x7ZaLf4C"
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Use compressed corridor payments in the joint-profile scan.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
open Pair54.Flow (force)
open Fixed (all)
variable (M N : Card) (i j : Fin 2)
proof_archive 1303 "jVNBktowELzzirmBar2u5JSEKnLMDWrvqa2UbI9ZYVkGS2IXzvlCPpiXZCRZlgEfUlyMpntm1K2usAYpVIPVD0RYNSBhDS891uKDweoK71DSwd/ffxisNwuAuutLwu24yXlVQZNrcUW4MqitAgWb7/cIGRDvAdESgrrc9NG2mPnY5SdQDFoGZaBWkQpw5AolIXoQcPBFDSaVAU5WlI0HrFBhv78QoOZSI4NP0MDVc+yUMccxiSNJiNU2P3Kt+R79OHeZkraybGHesOuxTUL+whOpts2Tsju/6gbKzh4lVv56btY21511UrjyegPFxYlsFX4YcGZ4B+hIi/YInZIX+Dk2zYZmWYtohNpnw3o0/ZUofS0XFdmr0Rj5P95KNMDdEvfuDrViWou+Pr6JIjpWLGfeA49Vvoz6u961752fbGdIHUE/r703q1iOsP0N7ODc9zDnD0+wc9y0tZJG52WPlTDUtBgassnpgXYKfOYblJ2qwr6FHBZ3bWrYs/TvDGfGwPQWhyeUCI+2j0YyYnlPjlxUL1z0OijPpYQvQZVZyT6nfPlxDj8m5avLidd7hltEbpteu2d/e1bPbSiV0yDc3V49tU+0NknOJllZmV7wkEDlWzhVaXg6bv2xk/UmZOAefHiPD9J4MWOURoFilJJiMUq7nC4SjmZTNInMSM7C8Gya1Cy2yQxq475eF/8A"
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Allow an independent certificate for the reserve terms of each card.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
open Ranked.Strip (checkedRear checkedFront rearHeaders frontHeaders)
structure Certified (M : Card) (r : Bool) (V : Sheet) (D : Gradient) (Z : Sheet)
    (P : Fin 2 → Rates) : Prop where
  align : (∀ i, M.testRise i = true) → ∀ s, Reserve M.q D (M.arm s) (P s)
  done : Done ⟨M.q,r,false,Z⟩ V M.source D P
variable {q n : ℕ} {M : Card} {r : Bool} {V A T Z : Sheet} {D : Gradient}
  {P Q : Fin 2 → Rates} {B : Ranked.Library r}
theorem Certified.rise (h : Certified M r V D Z P) :
    ∀ i, (Card.mk M.q r false Z).testRise i = true := h.done.rise
theorem Certified.rule (H : Certified M r V D Z P) (C : Ranked.Strip.Checked B V)
    (a : ∀ i, M.testRise i = true) (i j : Fin 2) :
    let N := Card.mk M.q r false Z
    Conditions M.q r (toQuotes M.source) (inspect r i j)
      (N.menu i j).offer (N.menu i i).offer (N.menu j j).offer := by
  apply H.done.rules C _ rfl
  constructor
  · intro s t
    rw [source_menu]
    exact H.align a s
  intro s t
  rw [source_menu]
  exact H.align a t
theorem certified_first (h : initial q rearHeaders T)
    (g : Certified (firstCard q T) false frontHeaders Gradient.unit Z P) : Earned q 1 Z where
  smooth := g.rise
  done U X hr := by
    have H : Layer q beginning.offer (frame (firstCard q T)) (main q Z).offer :=
      ⟨beginning.proper start_smooth.1 start_smooth.2,proper _ (initial_rise h),
        first_rule h checkedRear,g.rule checkedFront (initial_rise h) 0 0⟩
    refine H.advance X ?_ (hr 0)
    rw [start_offer]
    exact (Fixed.bounds q).price U _
theorem certified_next (a : Earned q n A)
    (h : Certified (front q A) true rearHeaders D T P)
    (g : Certified (back q T) false frontHeaders D Z Q) : Earned q (n+1) Z where
  smooth := g.rise
  done U X hr := by
    have H : Layer q (main q A).offer (frame (back q T)) (main q Z).offer :=
      ⟨proper _ a.smooth 0 0,proper _ h.rise,h.rule checkedRear a.smooth,
        g.rule checkedFront h.rise 0 0⟩
    exact H.advance X (a.done U _ (fun i => hr i.succ)) (hr 0)
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. The error in each integer Newton step satisfies a quadratic bound.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 540000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
proof_archive 1725 "nVS7rtNAEO3zFVOunRekvCKiioSEREuB0Gptr2PLzjrYmxvvBToaPoD6NhTwBfR8Sr6EmV1v7MRB4tL4MTvPc85sIlPId/u6upfAFBi4g9OXbwHcrYGZqVqaYLma6ExWtdx5R15WR/iooPXun4EJ/GrDFk5fv4MKgEX4/wxegAnowJp9GVtlDZGZAGQCDRt0WYXt3LjoZX8MUMs0V9jaG6EXpeRJfs/zNOW7Q8lLCVGwwKTwkjvfI7wjv+YQkcN7axT7fWnAmzEFheNLJAnFusBYNLKBroautCjtcMdcZ5B9yqzT719QRVrkCk6PPx5mdVqeHn9SpxQm27zRDZcfKC+vqAK4MABV5krUmMr+/0+OYYaDSqsy8WCiodrJrRhRJLRjaMiPQj5YO30ehPaJLGUdSy2yZCv1HDnO0G/MlVr6w9WAKXv8yg9DRDmSeCPLlBJaL9mKWHukK0+kfdX5NtOoHNPPG8ATRk6Q2VuypLFRmp0oXevGD7wKTciGypwTGOTCzLxFpOh5S67DGJtx2gmXZqNxCAFkkAP3ga9toBmHhgamdnuu0Hw7zHeBkoHNpTKc8seoG9qCp2kumvSrRFbam1ioWFLeVM98Q2in5D2jNxfsitARa4f9XtaetuKf9WqnvySUSfwriLHOvROwp5qtwiIsgmu6L53PFESGu1shxawG1la/eAcQMunMj4vAPci66pBjg+0TkAVnqMjHXUdOugMlUU07gKt8dujvrb8sCgfWZHgR21v2HEnAxKKMbTGObePIIbuhcjd2J22oc7XtQqgZG3QGsoc0uCFI0gQ1c7GGAjbBoIWekxBYcZVvXN6RbsbFADGWC10L1VCBPw=="
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Nine Newton steps give a one-unit interval throughout the price range.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
proof_archive 1962 "rVXNbtNAEL7nKeZoJ8Fg31ISUCtVqtqKByhKrU28ji3bu669bhIoN4ToDSFxLgckQOIpeBQ/CTO7tuOmXEA9NN6dnZ9vfr5pwEMoOQ/AEnAA9fsvNhzMwLu0XjHlpHLlgYCn4MEIXHsQoHKseMEU7+vTB+oPn/X3YDYAIOOCL8HKpIqvObkMKwE+zF4YG0vHFHgw8i29xFleSNQWsDWxcvQRl7EU/xXDbZ0nJPKGyTCxByrisuCZztlfyEoEJbwVsDER3oHF8LQZbqC+/abxLfAuYArWZuTaQ/2L0gilz1C6wfQRC4AxMFlB/fF7d0SpZ8wI4WKL2hFDuJHQjuvbr+hIv4BIY8GKWEWok3KFuFF+vw+t9SGhNM4vraTvHIDlebqF8spPub4Xa3hdf/gEuVz7LAjmWsg3bKmAOapgogSra7efKoRmO1mOqW+hEqFMA0ieg8z4itm2o51qDEeIwbtMNArM718RaB9n6OP3r16OU0hGSVOPveA93FbKfRn6Qip/hbcM/x4mUMAZ4jUJLgzugoex4FDf/Tgcv/Tru58DA46aNSZ0ZbVcjrMq9ZcyywiniUfOSYphzSdUyImjbpoaUjzKQOk0rXjHLmPa8k5ArOdrx40Yhqjfe34Cjdf9zsQiqJbK2KzNnN3AG15IJIgOu4yYWPGHw+xSiOa+733XzBMK1CcWgwVE+r1t4A1QhTF8HLUxTYWxJQ39/VSu0dKKTOuw2KjsuPa4fa/ynBfkWcvpx6NOtr1YVbwsH7ETVdeCBRPBriE6TlOf7rxXcF2WYzRpFWa9Pk56jNGKp6hIk1ZGcajOacZcM9fIGXMI4mvobWYbPFxzNszaXu0cdr20XJhOp/C3fU6GfqNNLLgX2+dXYyn0vM9bnTDt6KwTGoesVOdyRbqnRsvo7MZhjxl6ImAy6NGf6jXtjfPErHdcgYo4bpieNgyn6SGRnqKK/o9EOC3UmAdecIEEeAs4jBJeCJ7aDdmP5/c2wYnjdrtgsUXiC5w7iFSL8aLdwvsLwOpFa2ZFo3H3+DppKUOQzBptkJArrPEcmIKLbtmcOXqvYesumu114nj24A8="
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. A checked one-unit upper estimate for the guarded integer square root.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 510000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
proof_archive 1084 "dVMxjtswEOzvFVNKOse4tIe4vMCFkQ8cDIGUaNM4mbRFMicjSJcmD0h9TYrkBenzFL8ky6UoO8HFhbRc76xmd4ZeK9urPcLhoPp6G0Tf4pPBgHucv3z7jEJQNFQDzl+/w5QoJJ0N3qEYbt+WFT8pqyl7R9mhvAH9ihBRjJHCtCWdems9AWOKMLhfQJ6o1kovdpR++aG7mQ7nl5/xr21QztXSBtM6CEhoBCp2u/0B1nQnPMZ2s8aatlbHeufV7IPwc9kpOnK4D10ORRuL1oSXp7oRTjkoHiJy4S9RXOWIyn7/Qv+Mx92mPliqneVgzbOpQTQeOvLR4qPCw9SrGFvwYi4xDcRAOe/U3PfCOBSZIhGmVzq70DQxEd/QXfl6Ni54ZGfU9sLuYZ0JvSdCeSxe97TstAFriAS05wQjllEtEuV6IYyB3autuBpbkQH+P8YSS+aXUH60VpSqZn+hMMlXZXKImRxSjTZJ7hm98gZxkVeHZMJpnElOzb0WuEviuSCdZyWBVjW7VuH2SfVGdXlF0dRm7o69r9Lr0pl3ThmaiVtw/WT6VM0CT2FGdZ5FqrnfBN2MN2P8zqtSpA1HVZ22z7mU5pkkWEN4SC7LkmTlFn/d3XhZNijcMfIvxChUYFkYsbrcRVppmvuK2tQ+6f2vwiusyrGnuPkD"
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Control an average of joint integer square roots by the two ordinary averages.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 630000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Fixed (urn)
proof_archive 2102 "nVXNbhMxEL7nKebo3bRVgpBaFQICCdQT6hnUrrwbr9do60293jQpReKAEFyROPfCAZ6AO4+SJ2HG3t+QItREie1vxuNvfjy2mSiMuIC3hdJReQnvKlgChxgSmMMxbD5+ew8sw1kVVrD58h14GAfAJCLLcOmQJJwHcDwC/LBqvAxC9+9EjI8TXMdj0phBvEatjC8FvMD9D8KqtsDD+TgJ41YFgC8W+RrKyygXbp3wPHETgAhm8DBkDAmhaSQR1LbBKC1bJbJLasQ3ZMTRqb3i9uCiytFu5IfUojIbwpCBDLaOQ47OTnz3cVHPAfpIoYXhuboW5CHaMbtE5PgMylZkEl6K0hFFNrawPAcDJVwpm4G9sa3i719QxJYrDZvbH9d7Js03tz8bH8VKlbaMxGXE5/OoSNEz6LYC6FxpbtBki93XVt9SN7d1XVXGlRVLQULmCwo2n77SiGV0QsjnD6D2IAUV4s8FUuI8A4UKGpFjr+wrDO3BISqTIBysaKNfy4E0c6smM0rPq8SqQiPaJgETiSpX3ocbuBamgNkTECueWDgB5dCyShIylaHIUTEiVVq0N4dVdMhh2OOEDvA+KGsw7oOOX1NtT7EW8QSmxtPAY+66vKYNiKvRMOKDKFujFhTo7SD/M4Zd1FhaabDkdwp2fxo48RiOzvV9gudvbca1FNCkFcf96fjofOKExYWQfHdkc2FBDv0gDkOC/RMGUUfS3cpF0p0+SEKrI1sdcpVpnPnkXsGbRXEVEbezLhHPBolw0PMaclZ8fHVa5HOQPTebROEGw6WIkvI/rgRzAcOu48e/rsYgqbXlI/QndZqmKCzWXwdLvBK9ZUYuT9vcUsxXtOrvqPH1Fp41bfwUOUzgcVcksChKZdVSWbLpu/hLtRLzA6GLSmZwOvKxbRoudpS9Zl5oQaGu7xXripoSOQkOrOG69L2aGhF2RxqMkpmlixMFo+2Ho302oq32MBm0hwmRrztV5L4nhPZ2MvQwXAW4y83WO94SYN7RRKjcrU+R0U5w1Lwrzhb+nN1VbbX/svQOb9R8Wkk57KbB4OWh+JIMO/ZZDflWdsfj5ym6HRSAjl/9oDUFvYL1I8/tDw=="
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Apply Cauchy after the far-background average and use packed shared prices.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 520000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
open Pair54.Flow (force)
open Pair54.Row.Live.High.Up (fetch)
open Ranked.Strip (pairSlot)
variable (M : Card) (s t : Fin 2) (k l : Prefix)
proof_archive 2076 "tVTBbtswDL3nK3i0u9RIexq2pYcNGQpsHobtWASGasuNHMV2JSVNc95lH7A/2D/svk/pl4yULNnugvayNUAtiRRFvsfHgpdQNaI2KWc1RAUIeAUP337E8Go+ASgblXOIPjGTsKKAs3OI0qRlQn3g96DBxDGU2xquYX6B3sGfPL7KxkC0TrQ48BfSfUQM7gDcAUR5UxeQJgrPS6G0gVk8OJThMLbhwb5W+dfoT3IDO0wWSm7yFUTukyYFMwzzulrG6D8L7l1obZjC7Jh5y3C/wweCB2AMV0Wa3J7+VYAreIMpYKxNy3KDGwwARTwxK94ovukBzfjtGFP7Spr0iCOGsAYJ5DQHtuOK3fCXuO1wftdg+d5JECtwfT95puwn+UJEbBb/gyQL9AqrgAWWfKwCLNJTCAH9aMTKDKq+Tss43xuo7EaLTQtNLe/hyseeolUhDdOPYseTL6wQ+8QSiOBPd1P3yHIyuhvwny6OXuuYpWVHSXbgqqEoOdNch1zfvL4YxqU6MqO2fGpXJZOa06Xfv0CVEhfqDq58RHTRZjkpUIE5a4/rj2guIarw8L2o4RxxZ7j+rHgp9rg5jLyD/nrOKwLTS7QzH8hB1FoUHI8LYNQQvmUi1VBL0HazldhYyN2676iuJUgHaDJIaTCtgwmNZ0EMWtQ3kmfbtuUKIgHVWAyhkRHSFVO8GPSK4zzanZ7FJ/Y/PHz/2QkVxbltjHXXYIGmNPsWruCk9zH4cz4ydLv18W1WDEh0aSx9J1+SE4HSlZC5pDqAMizN4pQmO8HvMml6QGZj8WmEZZxinEjelfPsfWPFO06f7hN3upXCuDbz4ptbQvX2mhKkjxI3K4y9ETWdSF4a/7Ij/J/gGcb00elFdmwMsvM9Dc7HIC5gESco5lrD5cQ7XYZO6lSSNesjQ3U8Oh+3ku0czN8LbTh2fQ8Mdezcjs4GJxxaGSbkaD5MO+bI6Evjt372sC64w3AwIR5fo1AZ7pewJfEMy8tyDdmzZA1YeJKw2EI11OcAsGLyBw=="
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Bound shared populations using the exact small-group bids or the averaged square roots.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 490000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
theorem avg_mono (n : ℕ) {f g : ℕ → ℕ} (h : ∀ i, f i ≤ g i) :
    average8 n f ≤ average8 n g := by
  apply Fixed.crop_mono
  simpa only [one_mul] using Fixed.urn_scale 7 n 0 1 (f := f) (g := g)
    (fun i => (h i).trans (one_mul _).symm.le)
namespace Card
variable (M : Card) (s t : Fin 2) (k l : Prefix)
proof_archive 1328 "dVRLjtNAEN3nFG/p1kTRSCBAAwEJ2IYFEisUWT122e6J3TZu58OsWcABuAES98pJqP7E7mSCFdndVfXq96qSU4FMdh3lSHIo3OH447fA3XIG1DRgx0esFmyyIqlhMGCDGmzKBqrALd5gszDqkXD8+ddd6+nqNTdecqNw/PUHzzFUpBkNNEpzgGS1eGiVHi4DCLah2hB2M0a0PTUh07TdnCfrnMkd9bKkVwxlj6aSPdd0cqeEi+0K6SK587LE/Xd20e/x1avXfDNdrQb+ajoMqLB864L0VChN3JnU5p6MjbEpxanjXert2edYXErf1k5KB5kNnHCZNq1uGVBsNR44BifiID77uSrSrjWo1q8DhIOmHLtXZTUghY3hFf9LZJYzv406UP5e1TWSjIUxxSaTNX1s91zLJzksmm2NZ8gEkj1xDLxEFoo8a5oQIyOjb0dK7N5VeiLCRT/hrZVnY8os1sWETHDu3tzsqRvs4b6cj9i5yzU0N6ukLol7YwOEkeBbhtvgMMjSR+rb9ewJF1G9Z60UrpOdNIbBX1jdI9FoEFeMz1JvKF98YMKNrcLSatFueOw2FX6bmnY3lm0dbIK6vFQPTl2f7+LVprGJJVDmuWfSHnYTqS+mY8JLywSX/ObHsTTpRh/eyNRtR15qtvdcrt9kgSIgEUHKaxAd/gMEShGNTWgkD/PTNobBCSauyJOJLdZPzhkTlyanAfLchgTt4tiPX57kujTqbkw/OxZI+Tf7Bw=="
end Card
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Both conditional pricing operators preserve the capped joint estimate.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 510000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
proof_archive 826 "hZK/btswEMb3PMU3SqggJJ2KACnQDlmTPQgIWj4ytCjSJiXbUlGgQ4f2ATpn6dA+Qfc+ip+kR0lpHaCBpUF3uo/353dsH8gHarDpfEui8c4jC7jEe+9tjiyyeW0cXrNds30bSJk9OwM7h8/f8jPw80FBs/+u8Z1rPyJ7SMEvn2AKKBgcvn7nuMlxOao3nalqBGTkKOgeEUraSDnOUWPgE0l/QsTlrrDoOd+iF5WMFCG5aF1GM9CrYUzxhqO/fyHscDdmE7GR1kIcvbJ4MXI/9hpNs5bwzva4844BdbYYUd04ukcXjdMzulhJS9xw5CaUCbGdm+FmL5B1qV/F3LbJ0BM2IFOdY0BXbxMzk5dtkC4imytB5GXsm6a0lA78G8TKoOlZu9mih29Iy7w4LUmjpcHmuTpXO79zhdxSkJrEQMEniVyvOSy3erwW/MO4NngYtibiYQJ8lKrybinGRRVKmnAbTEXFkpML2hTLIHf8ncBOya/NnpZlFfz6qcZ/kT+RnuRdcDPtC2Z3nvCqES+zXCWWfIMef5hidXj8+Re0fqbQR4ppCat5CeLEEmgvqxasO/sD"
namespace Card
variable (M N : Card) (i j : Fin 2)
proof_archive 675 "hZExbsIwGIV3TvHGWEJWh3ZBoiNTQahSp6qKTPKHmjh2cJwCmbv0AL1BT8ZJauwCUQWtvFh+33u//ZxTgcy02pGthXVISiiMMLdUyC1D0mGDzB/s3z8ZRuMBMBfS3t3yiTIbXhibEZKZcFzkOUreyI7QMRSthsb4/i9aRXoT6crTPv1qftMuLmxmfA3NUDFkMSY/xgC10KQ8YSGxCmIDd5aBdSuzMgAJabLLnQcKoRpiuEGJLnjavuOSx509ypeVTHktmkYs6amuyYaZh9dl/motG7hXMpaqfufpkv6pPcyfciV1SfmECLPwpIMngvuPL6/3//E3MRpjsfM5jaxqGK12eD7FDXvG4YN8I/4ocrmN7ae0fvE+2orMxUrTymiDNKxzq74Z46ivRVUc+7uiLw7eU2epopAn/PkPNfgG"
end Card
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Transfer successful mixed tests back to the full shared-residue rules.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
open Pair54.Flow (force)
open Fixed (all all_true)
theorem trial_lift {r : Bool} {n : ℕ} {f g : Prefix → ℕ → Bool}
    (h : trial r n f = true) (u : ∀ k z, f k z = true → g k z = true) :
    trial r n g = true := by
  simp only [trial,Live.Radix.force_eq] at h ⊢
  refine all_ok fun i hi => all_ok fun x hx => u _ _ ?_
  have X := all_true h hi
  have T := all_true X hx
  exact T
variable (M N : Card) (i j : Fin 2)
proof_archive 1550 "hZO7btswFIZ3P8XZaiKOgE5tA6SdMsUxgi4JEBQCJVEWbYpSKMp2PBcdOnXpC/QluvdR/CQ9h9TVdlNrsHQuPw8//kxECnGRl0JX3AqYrkHBFdwbkcodg+kethBj4PD1J4Or6wmAEhY4vsKC24AnCayDSu4F7JtcNMwpn9tiLi1MjPptJoKYQVpriN7A9cfjLG+znLLY7bVTpx0814UVCUh8Uq4qAWvYo05XthyVrfDxZQo3w/uyTTtpXitcOoiNSKRF0agRZIPoCmfy/cwJxIVO/LyRagYnmRSWrP/awIYxsKYWrgcGDXdBXNTaClNyY2GBq66A2DvgDPsmCZ6MFZW9kzvchWPPlYJ3nstZaG89NN0yo3qXruoI3oNuiJ/pjdrevO1tuj9c6svcp+I+dbJ/fZFf4NgInXUluF1rJFcYNTgTSRBXXLwP5y5MYAfa9CM+nStP8DikNhOFEfnAvmGxftXBboVphl+vycO100e/T/wklbBW/auMTBS9YGUl8xIKrV7gqdee+d7ZXG5E8Jknchc48qF4nhFC/A8lljUg8fMLcAsZHL7/Is1SSYv/f36DSRW+aLEjfzewzBaeZBpqsYSl73NhseOxhV4yyEsD07HlwuUp1sAarqvuVH0nZIx1qHPyoqPsIfb+9FpjcosALXTPpakIYlGT4/qqDhzt4vDtB5RcJq6aKIyBduvMuqL/IR1xJDNoQY6m4f0FytwdGoQiyKKjUAwZuR4+hSiS8Y2AGxqbKtwWMgy2mdtR5gbF2sx8lLlFzcHRnj3RsqiaE50PTtRdm1DJFMPddXrob84g/9Ddq0eaf2h32tuxlR+JERrsLw=="
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Produce independent bids from the certified inner Cauchy envelope.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
open Lean
open Ranked.Strip (pairSlot)
proof_archive 2775 "pVbNbuM2EL7nKSaHLijLVp0gLboBHCA9bLFAnEuPQVDQEmUzK1EKJfknxd566QP0Dfpk+ySdGVKyFNtJi8ZBpAzJb2a++WboRKVQ2uJJxbVK5koaEHO4hl+sTgIQFdQgYQsL2EECL7jw7Y+/ArienQFkqoY1voJcKyuXCjekjYEYZjcwj56bAgGhwg8BiEX4EuBaKrNK+cOb9w7X+CHPQh4ejmVJx5sSxHq0CcILtOsUfd3AFD58wHP+RYboGr79+TdcQb1SBvc5BFn/mhU1gZRSW34XvDlAlAUIRJtHls9gAgpdwzQYmnetmUFzbTgscSSnJTrEY8WmAnFxGc4j8onc1EEbR0wgDIcYZ0m/LLe6ytRBXQzkiJ10NYG55Gw+J5FFt0nhmUrJWJXSfJIW5ujTH/TLy+FyjYumt5w3NRQNA+eytnoLVz/gL66mhcVUx9sAMG/cEhe5qpgb79wBZCrl0+mDrD+bRG1JD4/nvM4Qi/HuECJvIRyI1csVoyw7FBSGR/GCKPK8MH1JxSCGyqbke3oOeqdZyB4ihB9HFPXD9PF8xJ7pDc1szCeLzmwmsovBk4SPKC8SnZJs9wkHLAWsP4kBH1Gl6vP9DowngDUiWVU3lrkYSuCTQmL6CrjD1zu5qf6rGAiHJD/UlmNmKAyqfFxk1anSY93GG65cJhcoXLjr162HQAC31spdZFWZ6VjWipCmewk04/INFfVkTOF3CmigHCiAlfzc6PgL3PnJsWHa17Ai2vcKREN30geIj1c1QfgAlmd+T+U3Vccqh/Z/3S7jl9ecdYl2tP52ktZW623M1cl+KK2OVZ8RN4hfmBHMjRhBgKNs/n8ts/dDPaeZ2v6sk1NKvt9bnRa9nAUPThb1G9pOyHgfPU/MJJ/E3likqbJcPOE1KA3OhqsgynFUUyKa0hg22hzpEvr7Sxr33+Hfw8bwDFFcvraaSvZwvVI0Gbhqj4O6vl16h9y0V9p9ewUiqi+byMM4cFdgO7jwKmpgNsN7jm+juDC1No3yq+T16XRQA8Ft3hDcYEQOgnvCj+syYQ6C8wGuTwd4oFS8hFTG7jUiU21oKs1uevsBhHAlfbgcVWH9eB4M75XgaEN0jbOSdsm+6LIWzWi9l2r705ZW6gpzpP/ExTTUqIUvasfRcUFo8CKacs5cdXI0EkNZsVHIrPM2anC0B8G7Hp56HpjVVx6YYnPUA2bRsIdX7bbR9erW3YbV+z3nnsc6ixTvWpAarCd6w/q6uP5poPXcWz9OTE9utBI7PX6kFh0oEZViQuSQv6jhF0AnmNZnOzaoL+99N/oofMa/o52ydUe+nv0D"
elab "produceMixed " src:ident dst:ident q:num r:num p:num m:num : command => do
  let L ← loadLaws (r.getNat == 1)
  let name := (← getCurrNamespace) ++ src.getId
  let M : Grid := ⟨q.getNat,!L.r,false,false,← loadGrid name⟩
  let N := advance M L p.getNat m.getNat
  post dst.getId (withAverages M L N)
theorem first_square : up 4 = 2 := by decide +kernel
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
-- 2026-12-19, Kasimir. Use the constant terminal row directly as both reserve estimates.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 450000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
variable (M : Card) (W : Sheet) (s : Fin 2)
proof_archive 1265 "5VSxbtswEN3zFW+UYIJoMxpwgyJIO7mDFw9GKtDWyWIskzZJWYn/oF+RpUP7Bd37Kf6SHinHdRAUCNBu1XTkvbv37h6hkirMrV1hiGvlSgxHODx+G8utGEsnKtV4EtPD4/eLkoGN9oEYg4kK5Bl7ASysKTGWPigX+lJf287Ai1MUy8EfZ7OxTGzTXO40deCzs20g+Fy8yH1SQaqyxOU5LI/dQk3W0RqVdj4Ujjy5HSFTLO1JygjBtZQjq9Ml6w0T7bnDKTNMoibHYh4ZH50qNZkgW6NDJFVuzZQxOo4+jceuJkdcXCkX98XatNdmWcSzR82ZRhvCChol7kCo71GXqLuInj8kWkdVxDRU2KqgLa6KdF0rlnLDip9JkU4FbVn4274DvF5vMHuGEadTAt/2LB1mN8IaKja2E+u2KTi+PReQzbUp2MOlY53ZMvavWoMCo3f4oO+plDvVHCMb8SdX03xv8jx1A7JYtke9j5VXRZ7L4JTxT4P9/NGLtqZ5wIz3KjZOL4hfmBO6Ynke2XtTSm2Cs3FhWaTBSnq9p4EeZHeDfY7Dl6/JKF6BXdNS5bk40gNJlogvRygRX2URbe6HPaM+zuuD6C09B4vfPWKd37bK/S8+fr78SycXjeV/BXuZNvknX092vdbff23rLw=="
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. The reserve transform also loses dependence on large anonymous order counts.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Pair54.Flow (force)
proof_archive 859 "lZJNTsMwEIX3PcVbJqKKECxAlYpUVAELhBBbhCInmSRWHLu1HZV2zRU4C3uOwkkYJ7RVWfAjLzwjPc/75skFlciEo1upCdEMEzwITy5GlKPg7uPlleuGq3tLpXyOMZmOAJcLRXOz0ojuhE/aTuEUOStXJKsaZ8hRdhoS0wvMEhWGN9wV8ahgQ1fL0lMxeM559rUVhSTt40MEjR8h5klmjPMDgusyaDSJkxti8W6nWT+jGYwZpPmD759cBytE/4li+1ayX+KWnbDbXOIBkKSvyV4Rz7VsfGmM6nPY0jiurqTGyTeyaLOTVFzNWtOFrXrg3OhiYMsUcUbnLFp2Mm9gEZEmW63hUArlOLhj5tmgYolZeGl0QLH8qIpHTGYstXvGlJYHmL/CMQwOAaOam07L0tj2JsTFzpNetk+CKYesjzYxg/Z8mOK3FXh5ZOvwV2W7gNFqjcfd0HEIhflT6Wn8FQ23T0G+UNLz/f4GWyou7AqPQxhhYYsU9bg3T5WwFXEfTvBM+d+tYVqqRPw0+gQ="
namespace Card
variable (M : Card) (W : Sheet) (s : Fin 2)
proof_archive 1186 "xVOxbsIwFNz5ihsTNUKMVQqdkNqhSGwdKhQ5icFWidPGDgSqbv2Fzqztb/ElfSYlJChFiKXJ4jzf3buzX4zgacYTzKU2PA5YmC44nBAKBXxsPz5dOIJW1+hDufA7oGfUXUi+RIjt5kt5xXbzjcFRsWeL/gDhihjTXPHCYI2IPgSjDuO95NW6RCFN+IzRNi9YZOCUaoFmCW/0IQ2M3a7JmNKtqF4NpVdJ0jFVQsUDIWcCb1W495ZwJFoeBh6h3a6lNXL+ud+IrGXyglTNV3gq0RMqRkxzTQelDcsM+je3dViUqjgwWc693WrK5pp7WqRL5TUuJ6DXBhCTKpp+zVl2SbiSeCpeHfF/AW2yICRxOBHi/WD6yJWcpllyb4M7dv/B3kYzAo1C7Fa2pTJZSvLCdgiaOfYC3mFURlYCTmH5hUusI09ayKlt5AzJzV3GYsmVoV/GoO5zd/QNr7+8nd3hsWFzvuWajneBfUI+t7g/7b0ktVs/2/hBxKtPb4vhHw=="
end Card
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Compress the scalar tests for all profiles after the reserve scan.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 470000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
open Pair54.Flow (force)
variable (M : Card) (W : Sheet) (D : Gradient)
proof_archive 1404 "jVTLbtpAFN3zFXdpq5YXXSJRqU3EKkUVXWRRITTg63iEmalnTCCs+wv9wX5JzzxsjEOULCzdue9zzoWCS1LCGH2cC8OUGJrSN63rlBILcy4VfYataEsF3v/+/MVrB+uH4VKe8Dh37ulsQlRzSyVMYtlWbObMZEiRpR2dY/irC3/Pa2lbLuiRLPy2OWD8z8OekpKSjbD8IBUjFWPT1DttJUsUeP89ImoQq6XaDUI+MMF8bXg/gLfm5k2EH8CHPQmLD+h6xDgDcMkut/LMn86p5wlYaUalyzDISIZg08BF4HNGmxeHXu5/k1b1C/26NM96Bt3aJpatXbdKPlVrR5Jr6NFmfrd3KiKDvuge/g8XBnpjnataoeqgSl0XAeVQm4EWvY7d5NhIm0IC6Aj6kd0sbjLxzEY88WpS9Me55L1ucZ5Nr9FARnmRcUpLgTwQWx5U5Hn2BXNKbbaoX4g2FwUU8noR9HJ5CjnDDHvYXIyGFFQNiUVoRiSsZWtBlfR+6xrcvAzVHcToHAMgf5DvYrq6u8iE69/4+TMywdWMjy1FtDsxbMmnNjBy6+JC2yy0yh7kM+dLUchT7mlxqkTqOhPUONPv1r3xZVe/tiDhVtsWDlAKUHfCFCN87n/DboWiRd7gM1fa+eabmh2wVwx0BTKko+8it5U+qt7T0x6X8Iy/sUfkuVvXD/AEY4SfeVfxdgfPiOUbP+PYIxvUZSPhV5P/"
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Assemble compact scan proofs for either direction of a pair.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 520000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
open Ranked.Strip (frontHeaders rearHeaders)
variable {M : Card} {W Z : Sheet} {D : Gradient}
proof_archive 2181 "tVXNjtMwEL7vU8yxlayIc6VdJFoKCFVC5YC0q1XlTSfE2zRObWeX3jghzrzAXuEJuPMofRLGk6RN0qRbDrSR6tozn7/5++Ji1AbXEKJxKtpOjU4dDCSMYPf9K1gBs8ChdXNlESxcgjM5wu7bD5ijRfOAdL6BCQxmgTRrsEO/SpR1uIRP9Hd4AfQZZIQ3C0JtnYVBxHd4v+sh8J+3KJdoLLygb3FF6bdhv0wamSSY/JOr2185lYa4TFreLXPjAxw1bQ6Rt4xxnbltp/VrPmmZZ1IRw7Y5hfSBD2aB1bkJsR4DjNh1zFVRlMwZRDIhJo2gJ3Bdzzd5XcLdljxjSZWxIVXW+r0y9Qu9ei6FJkogqwDutSJT9q9KcAbEhtzNI9yUqV/g5hakA+e3MVIptc/TzyhPIfYNdQWSfga0Hgrap+flQlTP7unXfkEPIfz5DcTJaFBwDxHnyKp1JkGnyRZumIzgwMcxhqtiKTKZYiJeaZ0EnEXitPBpFipa8IbY5JpSKHyl3uNWGJ07FAwPEOp0WZjdQm5V+rnKbNQi1EPH98UbQsyEjaXB5cczOXkyY0rinlXJpyB3zIrL1aDUQ4jmnaItEvQufdAqxGAqrQuKAyGtRWtPcrOxfkyfI3QWmWrGSsg+LD+f58LxEHaX9BiYZ/m8QlYTy5f41XN3iJDKrRzt5FnCdr7mZdZOpLfixsJx4ZoSPUfSs/+i0B6PohcHqb6T4aoadEP3VnPup+9IqGvuB8U+G8FVCKIt23UI1anapV/d8pAT1a3dfT6FgqtuBd+H2HA7VvJadB1KzhWqJ6NXx30Pli3YIaf4RYauV0352kJS/TlTumq8Ck7Vxr8IqCloOawatoHSeCGcAqLWYBCSHaqGV3SuAM+MLXX9Lw=="
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Represent each scalar reserve row by certified linear and squared windows.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Pair54.Flow (force)
open Fixed (all all_true)
structure Envelope where
  n : ℕ
  m : ℕ
  far : ℕ
  full : ℕ
  credit : ℕ
  line : ℕ
  square : ℕ
  transfer : ℕ → ℕ
namespace Envelope
variable (A : Envelope) (D : Gradient)
proof_archive 867 "fVJLTsMwEN33FG9VxRKKyg5VKlKgGzZsOIEbO2qjNKGO3bJkwQIOwA04WU/CjB0cRxR2kd+bmfeJ0hUOrrMaWQ2FJc5vnwLL1Qwou1Yhe5Q23+gDaiwEFsiS10aHD6kUiryFErgRNAhk0t7Jll9Lo9XOIuu30uiHVukXulILgcx0nU2IlWsa2iDETJGkvpEbVpTqKXJrZNtX2vyromYVXq7f1OxaXdChxBviUQahwsWDI4V/MgM8cK3u7dN2V3nyVGTVmXIQ1LuN94rKtdBY3fpoouZ1TtE4ItdsZ/8sS0t39hyFNPSoOaQgkVRRtvO5X3ChFmuc9hgl32iLI0sv8tAr1TpgYOwUsGg3gpMw966hLUcRCyIlvhOyM0q5aCeWUTN5Yi1ZMvj7uXXCaWies510MEuOxDiSgK8v5pSMjM3+GhpTGMYk/YTRANOYNda9JqJXed8Zo8kVZXl+fyXm+eOLLV4h0JmJVSjmGw=="
variable {A D}
proof_archive 1049 "hVOxbtswEN3zFTdKiEDAGQO4gFMb8FB0SMaiEE7iSaIgkTFJJTHabh3aD+icpUDb3/KX9EgrihMHiRfzeO+O9947+YaMpR7eG2up9ELpEpIGzmEhxitYpvBFAvHd7vuvb5AgnyTsfv4GSiEpOKIYLUSfwvkJ8G8hOqVp4UfcFDLwxx8O3WZAe5ifLviZORRb7qK0HEqvjAbKAGFwStfwEb3oKH/M3SrfMPgrFOgI5u+A7pBn3t3/ZZitumz/t7v/F1FuKEt+IwfVMDjOagqPSoeKKqsZFwbgbFJswfRUYxpRDd4QrEKOU3Q6S6GI907112B0t4VPnpzPLozpBGqZ0yb3dqAsTFzwELSJRzcUD0eUMg9hibqk7jOgh1XsOVGohLeoHazETMyy+iA6C4T8M+9coyr/knst63zoXhtVl6N78ti9QOUqdltyuoU5BC6TNYdiyCjEWzJM7GLpOpRi18UU8zmDJBrr8+BPbqq8I4jC76VYH1EN+/QC06Rlc0eu6cj1lF5nuxSWeJuIaSY8nMWaO6O/4OkZVqFNuWebPl1k+VSLSKh5MMA15nbUOLw+LRK3HS0s0mPNot7ZB3VD4hKluhOVseXbe8NScVlkUpr+muUKuFfWMFqxftSWt2k/VNLErx95OjE7+Q8="
end Envelope
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Transfer squared reserve checks from packed price rows to arbitrary admissible shifts.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Envelope
open Fixed (all all_true)
variable {A : Envelope} {D : Gradient}
proof_archive 1554 "jVTBbtQwEL33K+aY0GAVjpUWtGULlYo4wLGqIieZJF5t7NRxurtUSBwQKlck7hyQ+ATufMp+CWPHzm6XUrFaKTPjmfHMm3k2NSqNDbxQWmNumFTyPWoFUQ3HMGXeDLMYbuZQkG3z6dsHiFqS5rD58h2O4gOgX8S95QcUMUQZaYXTpqyJ4dj5TNlVrwyCTfTojmYduTnhsoBoyroFz2AeW/vtTxc5YxqLPkeI5od0EPFr1Lwi9a8gOiwekwv9h9u7q55rnBp/5456PIFsTelrygZnVq1ZV4vSAIeM7J1oWlBysYYLg515Z4+S1+Ia2VteiBUrlc4xxavkDTes67Mg8qIIYtMvrOh6yFXT8txYPVfSuqTCoHPLSCazKFOJFbTJiVILxgcfo3vvtLCXXRJOcEYJcUXJ4Iw9PTB+hPy6Sl39aaOkgpsSqmFesPn81c/Nwu1s8TDhze1HEA4pTKC08IoBuGqQw+gC4CWgn3KwVM4SsNzBzDskhVpK212h+dJ+X4oVFqzXZFy11OQlhfG2pZDhJNeqdR2M9q5vUmqePmQS0tB6CqjFCEJAmnyGD40wtf0JWsS1q4lD3wlZQYNNqrmskFGdNfU3oucWzAglB/SiGaHzStOgURoCa4TtZgXrkQYWwpWDYx2QGld17k92DBQ4Iae9PiG6v4F6W1xg57C995CT6sNAz9iT8RAfpuM/SVX2kqCbPNuhqLhDWNoR9AxzmeC/eJat05x32MHweEzgiIy/f9F4s87A3GVy+3Ph7kl8Pal9j0aFqNOZJAzGd5BsEb10abZ7YYMJUEgD0U9tPVE9PnQtRF2tln6rLWi0MqrBiltImKFt6SCLYyIagF7CRaC4ZXzOZY7DwBwxT8Mt5/4WIXP7mvhoLIVEoCkPWaO9nZvZrd1jsYX7eWqftVNfy9620FXncXw/MR5oU+y2OYoxe3LwBw=="
end Invoice.Fast.Envelope
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Tie every reserve check to its canonical compact row.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 490000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
open Pair54.Flow (force)
open Pair54.Row.Live.High.Up (fetch)
def lineWord (W : Sheet) (b p : ℕ) := fetch (fetch W b []) p 0
variable (M : Card) (W : Sheet) (s : Fin 2) (D : Gradient)
proof_archive 1718 "nVXNbhMxEL73Kea4K8yqIA6okEql7akEEEL0UEWRdz3buLtrp7Y3TXLmAA/AuRck4LXyJIy9P92WBBCHKJ6/b2a+GXsF5iDQcVlCVMABvDOYy2UM0ZqEzaevMf2dqgWWeo5wMNoDyLXJEKI33CVcCCgSK9cI6xjyWoGC0WHnMU6kErh8m0PRmedkJgiAEh1IwoNxYnTtEGxQb25/KOaRbZ2S6RoUC3oKkArPtRGkFdzxu/zPQcYw/6vbvq9nzqU5wxVYsPG/BD3Z3w5+TrXP2UDsI57eC/AtX3lGtrn2h2fNsapLCr+iwjzE5vbnnqDZGH1zVAvpaAwf0DpPmUclRj0u9dQO75ya8jQnznudhFjeBI7AZlwFOoltH9OD+qiTeM/NUBus+mRTnuoFjRssr/AonH+P8sDpijqVyhkdKspgRrKV1RwuOm/WFMjaXWAWjeQlS0uuCtZSMMVrlmnl/6fSYVCnJXr1LFHaTS9x0hcplZ1j5qaUAKIZFTlO+F1ZMAJnaox3bHMYTLQkqUhyaYiqzZdv7Q6TmwoGLzxaBwuR5m/AFp6PtTFUBmW8z4OAmSBhxom0VxQqOpzHUYd8R11DFgetyhVctEy9lgtM3nMhl0m4SZ6G9k50x4azCdRWqstBwtNu2gqpjuHQ2pG2Aw8sjIlaU/FyqgtqyVM08vc0yvxBxLCEKF2BrvCSx3GX4SwQPiCjh4Ei9ksJD6kaNFurXJeie2+616HZCGhQgl/GLdqwrC9fHILJvdbcDHbqbALcwSmpcckzfxqs8LGuldv5mnW9P5xnFUrfOqWw0P85omFhH3lZU18RDxxax42jpDkv7ZZ9FX+t2D8qR44cR95aSuvQPzC2sQTqafk+f98Vb69rbnYgNLYWYwsP3SehLYL1cgfK/sBU8wUI2RhvLn4ggaVaF2wh8Ybh0hka7KSfMH0ZaA8Y/fzL+As="
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. An audited reserve row supplies both scalar estimates of a full card.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 490000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
variable (M : Card) (W : Sheet) (s : Fin 2) (D : Gradient)
proof_archive 1496 "jVTNThsxEL7nKea4FitL7TEVQqWAOEBVcSgHFFlmPZs12dgb25uEnKtKvfXSN+iT5UkYe5dlaWkhOcTzP9/nzwkVWodLcHZzJh1kEqZwyX2QLsAhlLL2yCBbkPeLw1JvydiRsf/2i8F0AvSR4VgaBdklVxikruEaPCxgx3hJDQ9jt8puTOeE6SHc3lNd2RrcBlB09HrZgDX1Pdx0HfILvUZ+JZXe8tK6AgWu8tQkX2vc5FToZBFymRfWKJGWnFEjV9aT8ITnU209vhHRHajnqF6As2ptwJQZQRWpuyc7wlIDsBGaU7PG2jbYVeb/AfdZBi6Vejze4ioe0yLJrlNWGkmoj62teQJCXhFci7kuOxrywqHSIU8T1XO6UrvEGFXp8BdlsqVKVP9irErelJQ4OaFYnM06vpoUDujDlU7E9FFyX6FHt0YKr6iKmJVuCZ7FU619HHkdzU2FDqM0SDbTSLHTXpu5iLaHhiK1NtjTfQcI1RYqBZUcuCc8dKOUQ3wRZuMhS0RckE/YxbPhsQ01YXAkUmUlacPTbrA2vsEiCBJRD7VK+TQwu70Hu8S5ZE9V57HqlKft4l5pp5joNnAThWhbE2YfxnV9JD45kb4yp9XI81XWLfo0VXZQGX83o0cG591raxqS1rKtBWGMP7YUxhqDc+H0vArUKmvspvfBCW+s14EkB4KNGpzpLSq+tMYO6wxM5fvvP4FwOTmPApu9TOwgbhJcWwRtjYjtiCsxCsr1XPhKl6ELRn6OBGM9GG2Cs6Ch0skcPR26pJzuPeqaAED20SjeZcc7iP8FsOBe7/Bgd5DdHWgG+x+/k8CG+2Hd4rgl7ce9o9RpxqqV7hURdRRVRCeJ5o9rzt6oDsb7SY+CSH3gFVmMGBj+wF7Xx/uRPjq455MH"
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Produce the compact scalar envelopes and all squared shift rows for auditing.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
open Lean
proof_archive 540 "ZVBLTsMwFNz3FLPMp40UBFKJBFvEIidAXZjYaVwSJ/UnCl1zBS7ISXhOAglFsvxkzZuPh4sSNeNcaAQ5MjxpyUMEHRp6fH18hjRyZpE94Jkn2inwdgPUwqJxFq0bIaY1U0eBHJ4Yx2iY1XJAuqdzR/tlq6EgFV7SLE/OcXqYdCYkYNthewk9XrNXURvkid+fVyY76Y3exPuIMQy4zKBXMKN2Vgl5rOxIPyzsaaVY7HdqFWBxqIjsTVxHXSRn11rBSdlMbiRQstqIcMWSJVRc4BF72Eqonzq6uZngNjb0K2IGXjvy15ruY53mWA2NoIhTKv9+p8KreFPA3otfe46pqTNqPynqlqYh0TnyH4n/6W6i02/CPup9Ni2s0+NPNt8="
elab "produceReserve " src:ident dst:ident q:num r:num p:num m:num : command => do
  let name := (← getCurrNamespace) ++ src.getId
  let M : Grid := ⟨q.getNat,r.getNat == 1,false,false,← loadGrid name⟩
  let val := ladder M p.getNat m.getNat
  laneEmit dst.getId (val.toList.map Array.toList)
theorem final_axis : 4+2*8+1 < (22:ℕ) := by decide +kernel
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
-- 2026-12-19, Kasimir. Use a single scalar audit before either target order.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 400000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
variable {q : ℕ} {W T : Sheet} {D : Gradient}
theorem auditFront (h : (front q T).audit W 0 D = true)
    (s : Fin 2) : (front q T).audit W s D = true := by
  have E : (front q T).rowAudit W s D = (front q T).rowAudit W 0 D := by
    funext k z c
    simp only [rowAudit,detail,pairKey,route,front,cond_false]
  rw [audit,E]
  exact h
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Check the low and high active sides of a joint scan separately.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 420000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
open Pair54.Flow (force)
open Fixed (all all_true)
variable (M N : Card) (i j : Fin 2)
proof_archive 1003 "fVLLjtNAELzvV9TRVogl5JWAiIDEAe0hiRBXhKyxPcYm4xmvZ5zYnBEfgMS3cOdT9ku2Z8aPsET4NOrqqq6uds4LmLZiYldJjoBhg4fvv0JstjdAodqMigdmIpbnYHgeougkJLZvCAaYEB7WXYqXkB5OCX7KTSduPXFH9qu1XNceyhYIyJTMPT0VpCNX9SoLcYjuw7kFCJx1qrbkyUoc8c0OX8q1KwucL7Xtt48yVTdcamY4DqjwlciC6GfQHNN2/CanbOqq5/n7qtWGInGOYwT7aInMUcOld8eW1tv/xBGHV3VMyVXLa+hGVCZxCRX+Jnj48RPvlBKhP5P3UmDrzPpUgpSAYBk9XBk92NFFOPFGpRezkjWfDiTX8sIaIzRRRyfXo+yt4tuE4HRIMqa5RkkSPV4jpuKf3yjZieNujCBxigyls8d7lhnc0ftKU4pAl+qMfh2T2C3pQ9X8C7Ob6apuoKQY8GlXnXj0keVVH7nFEn7/bFzNPieJVUzr9LPIZzA/eLIw5exulpRMnGgTl+s+uri5/zGmqFy8I+7u/De8cUseIlrpAyM6tWrV2fCXrjndJYGLU//7Q1B2KXWzpqHlvVl1pEInCyVyGK7N3lYvSrPCk5UfAQ=="
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Share reserve preparation and packed binomial means during proposal creation.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
open Lean
def partMask : ℕ := Id.run do
  let mut v := 0
  for i in [:29] do v := v + ((2^192-1) <<< (384*i))
  return v
def chargeMean (p d v : ℕ) :=
  if v == 0 then 0 else
    let extract := fun t => ((p*t) >>> (384*d)) &&& (2^384-1)
    let low := extract (v &&& partMask)
    let high := extract ((v >>> 192) &&& partMask)
    lower (low+(high <<< 192)) (8^d)
def flights (M : Grid) : Array Grid :=
  (Array.range (M.q+1)).map fun d =>
    let p := (1+(7 <<< 384))^d
    let data := M.rows.map fun row => row.map (chargeMean p d)
    { M with rows := data, start := true }
def travel (M : Grid) (B : Array Grid) (R : Mat) (L : Laws) (p m : ℕ) : Grid := Id.run do
  let mut out := emptyRows
  for n in [1:M.q+1] do
    for c in [:M.q-n+1] do
      let d := M.q-n-c
      out := paid (B[d]?.getD M) L n c 0 out
      out := distant M L p m n c d R out
  return ⟨M.q,L.r,false,false,out⟩
def complete (M : Grid) (B : Array Grid) (L : Laws) (N : Grid) : Grid := Id.run do
  let mut rows := N.rows
  for n in [1:8] do
    for m in [1:9-n] do
      for c in [:9-n-m] do
        if n+m+c ≤ M.q then
          let d := M.q-n-m-c
          rows := flexBid (B[d]?.getD M) L { N with q := n+m+c } n m c rows
  return { N with rows }
-- 2026-12-19, Kasimir. Store trailing zero limbs as shifts in the auxiliary
def putReserve := laneEmit
elab "nextCard " src:ident reserve:ident dst:ident q:num r:num p:num m:num : command => do
  let name := (← getCurrNamespace) ++ src.getId
  let M : Grid := ⟨q.getNat,r.getNat == 0,false,false,← loadGrid name⟩
  let L ← loadLaws (!M.r)
  let R := ladder M p.getNat m.getNat
  let B := flights M
  let N := travel M B R L p.getNat m.getNat
  putReserve reserve.getId (R.toList.map Array.toList)
  post dst.getId (complete M B L N)
theorem low_bit : 192+192 = (384:ℕ) := by decide +kernel
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
-- 2026-12-19, Kasimir. A rounded ratio bound propagates through a binomial draw and the reserve discount.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 520000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Fixed (urn crop)
proof_archive 1815 "xVTNbtNAEL7zFHPcjUNET0UVRQIF6IkXqIq1sdf2JvbabOymcUHigBBckXgDnqxPwsz+2End9koUybvz8+3ON99sW8jayAp2UuVFK9M4NXUDrIEKzuDu+x8OLHMruPvx21vWIL33GeCPFbT7+Q3UHNZw9+svKBus4BWsIxmd2F01QySmohOOfxvVzDJQHM4sCLo7o+EUMgRna4qJ4OUnGUJH5xrOzmG1xyyl0y5pVa3RmkstjShVr3SOITvVFhjxBXppajh/bc8wO7hs6l1MtitrkTciaaHAhFLGJiuBrfZQVzIX3GZvuyRBcFUEiEJcS3hDN1CUxbJOY50CVhiAOLQcIfiY8tanuMqmaWPSJD8phM4lEXQ6m1J0bAm0MWSdW+osBCCBR9nrSaY/LFBEhTuKdKm0MERn67Vi6k6nQSq3JBUqpHeS+OrkgLddRX1oHlW1QesLVEQ/djwhgB5zXZTfiqG/omnKPXwU7QK7U2dx1ZUxrtwnayGGDUYlokwsYAzndG4/4HKHBAY14SPopHA3dBL2FJWxYE/VNRqxJRHrnxOjPV+0RujtpEtxKJVgiyPTeCPx1KHv1Y1MF4lUJZlhA4IPZcWHlYQ+oK6MyOV/HFl/gwNBehIO7OO4blXVQK2xpZc+YJ7WOx3Lz/NACS5Jfbicp0bscE8idFN6JDt2/GBR8RlQkYUboKbeqlZdq3bPB762qJTA1hLr/2BEqqRuOdySgPWBhDcTspaL6tNm5qS6XDS4JlEb6zES3yGJAMK6B4UPHqajDfc67wc+7MPwjrYIWG+dsEhuS9R78F/4s/VMDGfrGYG4u91TzXHtfuRsDod40O7DCjR8mDmHKnXd5cWEz/GVEGk699+r+5PoLs08b4+M4hDkCX10OooDXIplnpNHcX2QJesJ3IuHR+wf"
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Detect scalar rows on which a bounded set of shifts suffices.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 450000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Envelope
open Fixed (all all_true)
variable (A : Envelope) (D : Gradient)
proof_archive 555 "dZA9TgMxEIX7PcWrIlsIi5REojDamiYncGKvsGSbxD8SB8gVuCAnYWyTzYaEwtLuvPnezDxtJuxLxuYFXn1iDfb8KEXgg67CR9Bln8EsNvg+fXFqG9DKYG8qi50zkKLylpOAS7V9+OIwCt9/lCZI5VdFsBSTimT7sOYc9S3aD3+6LMmrVXPHjfvVGHr8dhaTIkcV0mQinvhiaLfEXbNDffw/D1qJI8diWkrOetsC7Lko52hzX5lzfiO195hIaEwiCExfxTofJ4WzwcjcF0plB91DmgX9G8kCScei4n1ols5YXfGSk7cBupvXQ8aWTjvZpLx9txPVCB1+AA=="
variable {A D}
proof_archive 1256 "dZLPjtMwEMbv+xRzTNsQLZxQRUFd9dADQqtyXJXIbSaNg2O3jrPdFULigFbLHhGcFyEkQOIpeJQ8CWPnT5ttqaJq7Pnm84z9MwkqjRkInnETqrfwLoUhlB+/vgePUTQOXAYmUH76AWkPvAXtpvCMMlkPhidAv3GwLEwlgPL2517RqMnRbnn7AbhvJSTkUN58pn/nY2NnBDAJsr7HzBmTEWVipsHjg8c9+lzZJFj3O1lurXe1b5601d44MJrJPEYNp70DG1IeF3IYjmBxTZ45z9agpLiGCzePv1QyCnETcoNzYAYYlHffrXAtaFq7QQuJVwYSGD13XektXPA4XKscknm1gzGXCOX9L+brWPgvwvL+t8twabSi8xP60O0k7BJhahtiQoRGF0jOdW6vO9tXsez0579iJlgIpKVfn++xak7y7/lnSomAVXLr69d3aMtYZLedQ1YICt2w0/ZUVh+7VtvQbNUcipzLlROoDFfsxDRQMYNhnvDYWKyiB2C1zLRQ2VW0g8pgbl676gkVpwSTu4Hy5kv74BppcKScRzel2QqhAw85R4/IP62e3XIpcWzIbUeNVsrsVxVC2Cb6/0tYo+PkRB0W69a8dGAHfNhet/Sgz3xTMF112u8uGzgLGSsRgb3EGjwHy3l9kd/gtJLWT1KnZ5T++2ccyEHkTnp6TDRtRelR0R557RP5L/klBjMW8asgVnqJDUF5sWjCA64IWKJpaWzo7u0AYIrriprlA243hSJxLtjCci5xBedNMGuC6fzkHw=="
end Invoice.Fast.Envelope
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Propagate a discounted shift through the full row after checking its ratio.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 520000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Envelope
open Fixed (all all_true)
variable {A : Envelope} {D : Gradient}
proof_archive 1783 "jVVJb9NAFL73V7wbtmKsJseKtEpJpEitUFs4tSqjsT3esD3peExaFokDB8qdcxHiAL+AOz8lv4T3xkscUpZIsWd5y/eW71nHQiqRg58luQevA0hhD1bvP70Fi+Nq4uJ5omEKq9uvkNpgeXiaml2AOx93ATxCudzeAfxZYaNViInGKxLstlYwGNqoFRmZ8qriqi/VHdRytb1Sc6WNvBalfhonIaExEmB18GwYg1aVaJRkFmypUGiN0J/MpfSsZWBvDN4NWpOe5kkBq7tvR86xM1/dfacr45bJF8AxIzcgcxFx8q2WcHF8CVyDwY0nMX8pYEY6Vsa1YKVxaU3oZII+p7RA/JlgKsww3lguEZ1f6TrJgyF0Dmw3X3SG18BOHOacNsD6To7AMxqYjQZaH8FvjtK+o15QzhOuXR4ErKw8Rm+VRLG+JIMixLISgAPmzNyRO3QOGMLAq58/6rjPCRIuFI8EC5RcwNSlf47dpQ95ESCAkCsbS2MFD9O6etREVQEJ5taD8T5Yc7O2emkY1pLimvsUic+z1jwMjWCZ5AsOsshu4GIhl0wW4hKqMikiOLfhxHa14kUJYVugbaAWIn0+ogK5uXk3gLHnjG4oFOzam8j/iXvU9ohJPqZ8YHpunA7SwahLPyX3vtBGCPO0hW5RXfIqY3iPL4ggsnd0y2aplPA1K7FPwYqJ0h/edTzLHSIbXREr+px4XOvBtGv/pNBKolQcmE1Q+TqRBR4sEx3j0Rt4JVBgvG8SYHI5J+UYdmsd2KgFeXWIeaatSJXlSdGWZm4MlpXvo4Mk3rA6q63WTG0sr92h8AYPa69bTg+lzFysIhNXjKI2KDzMoLgyS+rxZkmtjsumI/sk8Hnhi8yQfIbeVx+/GKE1HWbIBJ5lNB6oIVKIU+qHlhyAmUUjpSjx4kE3TrtZZkRaBp2ZxkRjZighyxripjh0MXPbg7BP4wZ83UtnZreeGqmD86aZGhSeuE5KXVJmqABMhqwQzBS39bi6/YxV3bT+V5Drr8f/gjXmnm2Ym2/EHGyp1NHV3y/rvgmG3YKYhu7QPEeI9tnOLw=="
end Invoice.Fast.Envelope
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Use the short scan whenever the row itself certifies the ratio bound.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 440000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
variable (M : Card) (W : Sheet) (s : Fin 2) (D : Gradient)
proof_archive 850 "hVLNatwwEL77KeZogzG0xy1bCNlALmlhKeQQghlbs7GwLCmSNpvdl8m1fa08SUfS2pBNoQfj+flm5pv5JGgHfjAubM0BVvCLfIDVGnZ7DSOcYP0dyrtGUECp4B58DFaNV3KCTSHm2qu9kKnM96jhrnnmz8XCpXMs3VRFGMg4mnJVi515IR7qcaKrZH8uiV27YwEgdXAmcephYN/LycLDjK4zxVpqQa8/d7UnJ1HVnUI91j8wNChES891b3T8tzJQCneKYnhotAntEz0uDHszWUWBWky7lQPzPJPL2yZ6sIbg9sQsmREwAD/llgXQWnVMF2rNeLGQZX9APsBNhNvmy+zf8th/CHBtnKM+8JC5+9z/Rr+QMpaaPkPaqFXK53kCBpFcd4AHZw7XZq/DI2CY4/SK3DjS1MTgRZKzWmdVyjFOHtk4RePERh8NUcH72+/uCGaiJ6xt8/X97U8xd73lVUtOfpj9LWMvH4cj1jA+CcyXD+gCn3SHyvO9/6NH2qS0CRP4SW+lJ84vasH23D2+1U3cER0PrqKlpA+8+X10V+tiUTXHGI0RdfE+cmaoWMm/"
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Split the exact terminal-corridor check at large loads.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 420000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
open Pair54.Flow (force)
open Fixed (all)
variable (M N : Card) (i j : Fin 2)
proof_archive 646 "fVK7TsMwFN37FWdsVDUSKgNUKiPq0EbsCFXXsaMGHKd1nBaYETMLP9gv4dpuMS+RKTmve3wdqSqoRyrdojYKQ8IUh5f3DNPZAKhaWzJYkMtJShDOMlS9gcHsimmAtI501wtcwERaMP3TK07e5uQ9ui/HZtxEqkwUULZGRrvQnGNGzajMUOTb7FMCDJ2tSTNquZOPeMCzH57gJsAa+6/Z/lnmnXKOowvUuGejZusePMPZXg3kaS/Xte0cryO0nWC4zNO6gjVL2gUl6fk/q5hkf+a4tWqtamLWak16p7p4JUdx7BILz0JPDhKJD/O/09Nw6CLnSjfEdn/utvd9kspXFk8sXNNOYe4/u42u3Spc0O+i/CMIVts9bg+vb9hQLUP2Sm3vGO9N1WqZ4ASlIHKYMx4AfvsA"
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Control anonymous off-diagonal entries by the corresponding full prices.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 410000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Pair54.Flow (force)
theorem coin_mono (r : Bool) (n : ℕ) {f g : Amount}
    (h : ∀ a ≤ n, ∀ x ≤ a, f ⟨a,x⟩ ≤ g ⟨a,x⟩) :
    optionFee r n f ≤ optionFee r n g := by
  simp only [optionFee,weigh_eq]
  change average _ n 0 ≤ average _ n 0
  refine Envelope.avg_shift_mono n 0 fun i hi => ?_
  rw [zero_add]
  simp only [toCoin,cond_eq_ite]
  split
  · exact h i hi 0 (Nat.zero_le _)
  simp only [weigh_eq,down_eq,draw_eq,Fixed.urn_expand,zero_add]
  apply Fixed.crop_mono
  apply sum_le_sum
  intro j hj
  exact Nat.mul_le_mul_left _ (h i hi j (by simpa using mem_range.mp hj))
namespace Card
variable (M : Card) (s t : Fin 2)
proof_archive 895 "hVKxbtswEN3zFW+0YMPI7MIt0CLZGmQvAoGSjiYjilRISpE9d+kHdM7Sof2C7v0Uf0mPsmK3TdJAEMDjvXt89+4qkqhco62IFLBanwGhFBYfl3f8e8jOosYOJdZvcSXisjCEGWc7F6lCQET0HR0w2T8ZKUx4TJ1FRc5Tc3otdzVmCit+56Qgla1HSiarOXntSeqBg6Rhhf3nrxlrBGaCo3optQ8R+y/f+Bz0LlUVYyIF8928HHOsihOSE++dMxlWI8XfWqc2J/izTbA/KLZcW4rAWiWffv0EDaKMMJR7afhGiZ5wkaCla1rhCSrZ0mu6z4NoCHn2XGydb4RJntQQKFKTQXM9nDVbfDoIWkyoVHyDLmi7wcXRWdkZJujJv2KrP/ows9xU9cRWOy/n1X+Mc23Uzl4SwcMm8doGXdEHx6M4eMms2UjwKnR0d4Q/mivaljsunbZ546zjG22jdyigCgxQw2TN5MyJMKe7RbinNi6i0OaGYWl3LE/D9mRcS0vRb/KgtIwjMz97Pi64htJpv1/CVRPuFuo24d7lzH0Y+x8mp9mllhT2D9+LxbB/+IGcPzXwTm5RHTW/gWtoIzJeoN8="
end Card
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Use the full diagonal estimate for every anonymous common charge.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 470000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
open Pair54.Flow (force)
variable (M N : Card) (V : Sheet) (i j : Fin 2)
proof_archive 1950 "jVQ9b9RAEO3zK6ZCtmIshQJQRJD4EEqRnBBCNFFkre3xeTnf7mV37xKuoqAAemokRAESPT0/5X4JM7trn/MlkJtd78y8mTdvpsYGDHbiAmtIDOzDU627FBIFFdR03Xz4QjcLjs4vpIJ7Kewf7AB06KCR3msJq/Ej6IWTWr1ABAMKkuNcKitrfKatA7ZtRGeRw6cxTqmXqmZPW4kOn+tzBXuQTITL58sOHoSjqAkqIFqwaX924NKUA12zcWkIvONa1AbnfZmFnkHScmkf37NZBsd5redSCYeWf8ABOLPEdMQHxQdIZnR9aZAA6G19iSBBp1lu5Rp317vVbg2bT98p7hk9lfT0EB4NzzHYJUqTZmB+3z8f550mMgKJbwi6d/aoM1j7RJsI0zfQXDX0IAdQvqOgVs4XoFX3Dk762Fl0zEphke+lwSqrtKoLPCukw4xZLTukayabQuEUylxpV0wx83nGn4lt9Tn8+dWj+7zuEy7oOU5FmsXuUJxT8sMLUbm+YwWF9407zptl1xV6hcYnTk3yXTRQ+E9AQ0xRo9ijw8bx33SnJgW3ctpS/pZYfI3W19wsleepgoPHBNloU+FWSSFRIJrYTpHN2MIuy+2BugiK6AymdQgXhLtioIVQ2MEkNyDhLVfRd4N/qV7nQaBEJTklk/xsqR2ZsEcYB59qCnfu3GrHmoxmvmYjFrK+vWDuYiiCg91Q+MOUk61aYaZE3IRUxigxD3oZOJ2MHrbDxOiFKKlblIMVc3ziz1y/TywGTAf9SeWMjhm2l/XoPbIecCSW27QYaAkSnOQriecFp0CCiPGzshNq5l3WaDQLrBdwGwV8eqUWXgtcC5FOGyDMbv0fayKMMy8UWl/Ku3PnrxPRr5V9ilTRMtySHl4GpsRiQaxwNErqCnMLureCiD6MC1Mp0kc7wMWWDKCD/ZHXar5Hd3MOJ3gKwsHRTX34J/3e9ZBdF510/eXP7zjXfFF4QXu9n5URxNDkKLys6YTLjuQK81eilhe5H0PGHqURR5GPPt4wTPyH12YuQp5MY8gONp+/eVtfPE/AaMXGoS3mWulhcnl+fFsfbzcqi+INhFH2/Ed4Yvvs7nbX3uWJGZbd+Oi3tHcK3Gy+/kgoGT/zae6MUBYO872Mf3p1DP/ubb7+3PkL"
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Produce anonymous full quotes using only their conditional single-owner prices.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
open Lean
proof_archive 971 "dVPLbtswELz7K9aHApKVqIkaoIWBtGhQoAggAYGRm6ADIa5sJhKlkJQfOffSD+g5lxza3/KXdElKqV0kMGCTO7PD4XDNsYKVWK5umOAQZDCH70rwEIKUlinbaFpKKGmz//GL1qrdaNpkzIT+B+aXcM1j1Uvg7QSgRgNrW9QbxA4ysN1nA1AhQqDBjHJEe+hFeQ8pBEmkIxI9o4+EiuQYbOHyM3UCBOs8izsmFFBzMQ1zZq4lx63lFNNRXGyRW8ngq1JsFysmlwgXYdywzgkKkvMWxPuE7iLeJeHQy5q2l+Y/b+5op5onMzJXTCGCut2gguDjLPDIh5l29XFn7YWQDLpNb6DtXUg2ufE0c9MK6ar3uIM0Vv7aBFetIp9CQj5fIb2L0RYufLYevnsb9vKPVrhjEmsnLajD32/gDIa6wVuQzER0F764KuHxDeJF9CpVoemVtJQJp3Eyiq2xTq27o4m6oqV7mbGwGAfpcNg6aF5ewBFfG7CDWLHpzG7hs7XpSJfO+TyLH6Lzo9xKnxsBp/IA8oruGAedlgflW1u+ynnxJV6i+QbZcTKiovP2P5/hE5gVSgqd/N7SNLuhdyysNf77h42YzepIiQttGCWaEcFGYEkcFgNxSHj/9JssntCjnlSMdIdv4uyf/kz+Ag=="
elab "lightCard " src:ident reserve:ident dst:ident q:num r:num p:num m:num : command => do
  let name := (← getCurrNamespace) ++ src.getId
  let M : Grid := ⟨q.getNat,r.getNat == 0,false,false,← loadGrid name⟩
  let L ← loadLaws (!M.r)
  let R := ladder M p.getNat m.getNat
  let B := flights M
  let N := travelLight M B R L p.getNat m.getNat
  putReserve reserve.getId (R.toList.map Array.toList)
  post dst.getId (complete M B L N)
theorem high_index : key false 0 0 9 = 45 := by decide +kernel
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
-- 2026-12-19, Kasimir. The first common quote is independent of the two outer counts.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 560000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
open Fixed (end1 end2)
theorem swept_empty (u : Prefix → ℕ) (c d : ℕ) :
    swept (fun k _ _ => u k) c d = u := by
  funext k
  rw [swept_eq]
  simp only [bg,average_const]
theorem startSide (c d : ℕ) :
    side beginning c d = (fun k l => end1 k.size * end1 l.size) := by
  funext k l
  simp only [side,beginning,swept_empty,Nat.mul_eq]
variable (V W : Sheet) (i j : Fin 2) (f : Bool)
proof_archive 1062 "jVNLbtswEN37FLOUEEJwsiriOoWRTYC0RREDyaIwBJoaWawtUiJpy3bRXTc9QG/Qk+UkHVIfG2mABgQEDjXz5r3HYYY5WMeNmwttEKI1XMMXg7ncxxAdKXj++TuG6+kIwHYZiZVHvDjG4MwW4RGifKsgpTW9gSWupFJSrWKQ8A1yWMMRxqOMuji0bu47tWhGN3PBFfhin0TFn7lLlhtqcUbo8YRDhKJcGutuucng6h08xUm91Q6z817xyBVIlSUgN5sDRHUv4qU2MagjOr28+s2qBEzhdaIkEJYHAhXcoqWz95MbsLKsQCti9PVUxUJT9lHuMHngmdwnuTYCU6wZ7p3h9BVoLcuRUkOVzJB9QrVNRKG1RRaoC62y1PNmYZfzjcXFy66DCGYbrFyKZeUOi8GtAJ+2JnzvPPsBEdKuhudff8hwcq2g8HSRj/DUqZ4G23orz66p9rcUUG8LFOv/GdviDAbyqiLqluYk1WuKpXJGd+5XFBd8h3BPnPqh7Ji2AO3vOx9UyeUERMHVCofcCxGya+AO7iagS1xxP5gN3VChm39U1MSuhtzoEky+Ya/mmF7BkBamcOFxafAU+rl/QJ5BAR/SoKRKrpJLuB/UbaCBounFzTz74F/Kl5oOxm8aUA8ybmG8nkCio+LlzvxzPo3GjLXviO0kNqnlJQZgvzzIYvQX"
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Use one terminal scalar quote and one monotonicity check at every load.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 450000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
open Fixed (end1 end2)
variable (W : Sheet) (i : Fin 2)
proof_archive 1685 "nVTBattAEL37K+ZoNULYOZUEt4RAGwiUEh9yCEGspZG1WN6Vdld27NJbL+2950Lpof2C3vsp/pLOaCVhx4WUEBPvemffvvfm7aaYgXXCuDfCwHABZ/DeYCYfAhhuabL79DWAs8kAoEAHGQ2hqmWyAGdqhCEqNPMNSMhEYTGAESxg2xbXXJzBMKsVlDB5BajSMZSRlVsM2prV4xqjtWPYvhJeHOzjjbaqhcFpvaQjalgNUpLg0LppJ6Pha/R6mggFDE2kGPydcNGsINq9YMlLJHWYSWPdpTApnL6E2yCyuV4rvwyjYOBy1AaXgMIUmzhjq6rOncemJb1txIJ44FI7hMo79taIVKJyUa2kA0n/pCimMkUbFZi59sQEJnDIkX2abVi8XJagVbGBO48cCmvR2lBmMZ8Q7mOGxBTDDumettcq00UKNpeZwxQKqRb0pU0qlTCP8FukG0Hmhsw3nmltXShWaMQc4y0a3U8SrWiJ2xdjdd8b1pwdtx58aD37SB2mUQW7zz/Ib3Itp+lBC29J9qSxrPNxr0UVd8hjXuZIYZRP+uqxehdFWZJCS/mI9YLmUjmjW+tLmuckC66J1KKJ3cm2peoB/PIVT8pofA5JLtQc+9qTpKmuQDi4Oge9xLngQK7hjmN1pKQidhVkRi/BZEX4zxrTKejL+ihyWzl9CjnzNyhSyOF13Kgpo9NoDNe9wgLWkK87gReswPsYi5mmX0b/m1IGGnko1tWT2aPF8i8OE3XRiFPhSuI6tmKJELd/jHWUGmmfyszRveUQ3fC+p+JzVPj8bPT99nnoSpp8MIxC7gi9ca42ndHDAwsC/vA7MoGFf3gnzbOU8CAJYPftZ4F0vYWydDKG1Nbdt1900GwTJ4KuP4gDPidjz4gq/vz2bGYMJSKPgY0le43pzQk9y5Cuc0oXOZb0wLTPJk35kSk1ndYNZk2Xr2D35XsDiQ8iofngueAK5yDuB38B"
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. The shared terminal group completes the single-load certificate.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
open Fixed (all all_true)
open Ranked.Strip (cycles)
variable (V W : Sheet) (i j : Fin 2)
proof_archive 1575 "lVRNa9tAEL33V8xRoopJm0sxOCUE2kBMKTYkhxLEShpZG8uStVrHkkuhhx7SH9BzLj20f8u/pLMr7UqySz/wwdK8NzNvZt8qwhgklnIumZBvRb5Zw3jyDIClKZxBvMmAweRcvzpnJ8zVoaAfOgma4I6ClNikOmEdpliCFBsEhz1/4TakymYOCIEl1KYKQIoSljCG9wJjXpEs2D/9oFJetX/62eOkhxyq5tUd5x2ToyClLmXCBEbzMBcIp03nG3BUV59+JCzABc8yni1c4HBPzVOa6tRt6wA4TsxFKS+ZiODlK7h1R2vGxWVeyiFfJkg9VoBMpLWvOOAUpHL/5ZsLzrKnmF53EBporDv1ZRb/LDOEyVH2fwypVhfUVKHkqzXkWVrDh14pb8ofcDRjEa9GcS5C9LHw7nOeyQYulX3mPMK7YQnbzCu3uJY+rtayvrML0mn+QtvuY7uhT+Ak9HRgyhu41XIneiSzqt55FOo4VJLh/2HmpogdeZPFeRqBTaaQOpwMlVP9fNleg8TcBBMKIAkOQjtIdgehCpKqdzVMuIakPmCGjdjXPnET9oBwpSQqgpabUNAg1wPkioQYZDpArkmPQWYDZEqyDHIxQGakjJDIHqPax1bZId8ebbygZRYQi3wFIk6933KEWbildRdD+QUrFkq4sK5QSnjGJWdp44X942d9brHX2cI6IjaeaByx6Pje30zkRIbco75hQtMGVUVHPPoGqMwZL7HL6XuZbEZb2H/9TmyyLZjBCq1Gf2vpk6WOvx3mvL0Vpb7C3ZSodqEfXc/QLXkxmI+WQH+up7U3XMukBecSNRHVArip1jHULC0uCFdf0l8="
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. One checked terminal plate covers every requested load.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 1200000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Ranked.Strip (rearHeaders)
open Card (firstCard)
set_option maxRecDepth 30000
initialCard boot 28
theorem initial_done {q : ℕ} (e : q ≤ 28) : Card.initial q rearHeaders boot := by
  refine Card.all_initial rearHeaders boot ?_ ?_ ?_ ?_ e
  · intro i j f
    fin_cases i <;> fin_cases j <;> cases f <;> decide +kernel
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
  intro i
  fin_cases i <;> decide +kernel
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. First pair at load twenty-eight.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 28000000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Card
open Ranked.Strip (frontHeaders)
set_option maxRecDepth 30000
produceCard boot step281 28 0 1 1 1
proof_archive 4926 "5Zhdb9MwFIbv+yvOZSykqnaTNkUaCMY2hNiEdsMFQpGXONQsTSrH3Ri/nuMPNti4OFgiN6hSnTb2ed42fu1z3A99Pez2ByuvOgWNauFclPD8CFptRnssTQP4+WoY7Kx/0vUidjVDb1230aq9KPnMbtVg1A6OF5XrAXtp/P1WdqOCDAnzeivNFzX6EH78WyUbZUZYwILhWwFHYM1BufhXd0irdaPg2bUyveoeADwRUMCaBhCJgDWUNMAyEVDChgbIEwEb4AsaoUgkYHzOaYhVKoIDFzTEOhUhgC9piDIVsQSe0xCbVEQOnOq5VFcjgK+IjFRjI4ATrc1TvY0ATnQ3T7U3AjjR4DzV4QgQRIvzVI8jQBA9zlNNjgBBNDlPdTkCBNHlPNXmCBBEm/NUnyNAEH0uUn2OAEH0uUj1OQIEdQtP9TkCBNHnItXn+KWg+fxdILiQSJFdp7o/xiQFeyXKij/V2x56uIbvUMPRC7iQdu4yPf8remnMcHupdoNV8OkznBnZaNXb+aHXv0RYhOEMMpQ2H7fDbX//nUvrVmR1YnJ1K2JG5dQtJ1e3oSYyTl4+uTyXBRVkfcX0+grqnu30rabXV1L3SadvPbk+t8fmZH3l9Ppy6jr6OqyjLohVo73UPjZl5JvfR57s9vaOOPTkYfFW32RtT1117Zdv6op99ijCe/mXAfZSN1icY4wTiTd8Xc9/luxh6AzAqFb3CmplrG61aip/DgCZxmehZVc1A97N7in4z2cf3GCnq9MYrcFHyOBl9TjW3ak/JcjOY28c+NFdut5+coxuYrgwnlgZNSpz4yfECKbtGAYEyMZa9ii+crNrhMw11ddB9//hZThd8UcgLBxUsHCcwELRz0JlzkL1zEKFy0IVykKlyGI1x2LFxWJVxGLlwmJ1wWIFwGKWzmImzWK2y2JGymLWyGJmx2L2xWKGhNPFpzH/8jGG1ManECzs1aHJQ1OEZhWadWicML8ueIv7yetNFt6rrexuMIOr4sub2flx9gM="
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Add one unseen visitor and project away its irrelevant terminal labels.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 520000
attribute [local instance 10] Classical.propDecidable
namespace Pad
variable {q : ℕ}
proof_archive 1348 "hVPLitswFN3nK+6uNhWhgekmkA4JTFfTodDOKgxCceRYrW3ZkvxIw0AXw9DuhkI3XfXb8iW9kpzESYbOxrqPo/s4x2KLheI18NbwfAmbKYzh87rg9xC0aE5DCGo834scStg+/rIR7wbl61HoQzCeDMAGh5HMNbRQD0zCpeIZZJzl/apzRBm0YHoH8xuZ86wwa3TwPsAmRlxwUtwf24c/97BZ7fLlac7dDxLMb398txMQiCHotkI3hAms7DF2yMrNdd4qRlgvt2+DjSewWONd1cB8+/jkUZSXlagd1q1+5d24yoEe0TR5h1VC4i8VSi7tworHIudwVQ6NYsjbJYXAI2wtg7zSEGG8ZZGBfWKlwNZvbc3TYG2DyZkAH5lQVoTZizIcErN+YvaiPrPe939aneLOdAMGizPtMOb1s9ZOQ1avnF72POjj2XISeprq54hiNqirrAupOHXhBcq2Y9C22rOIQgmdoNwQ3NpZH37jw9BozaRM0WRofmDqq4YSveboxXwysgj9nlWXuAj983Ipv34F259/4c1uOd8QbkHvmaiAhT1aGvtL92AMmqOf1KdIdxSyoajm7uz9fhnTuseMsQRcUsxrkRUg83QN82tR8yGLIl4YTZxjREGWijXXTBuiE9lAMLrothu9DYc1S3E8DMVKZpZf4ta6YWaYGioUNk+JiGnMUs2J+1LslwquO4/lS2JU5Q2pPLI3dywVS1M/+Ss3+hc7+nmYPreRfbG8FdpoitWorqKIeGrJ7jHTb1zJg+cgSW84b0l1N/gH"
end Pad
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. The extra visitor stays inactive during the two draws of the terminal pair.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 530000
attribute [local instance 10] Classical.propDecidable
namespace Pad
variable {q : ℕ}
proof_archive 1261 "lVPBjtMwEL33K96xkaKIBQ6obIvKgRsr7qsqMskksTaxW9tpG8QRIXFF4s5fcOdT+iWMnTSbLexK9JDOeMbjN+/NuIq0oQZGOEpph7khYbDAW63rCHPL5jup8Jxt7Y+ls9ixI9h5L8yd92bg3/w4pL7i6H6wdzh9/Y610w0fbie12sF+yXbH9pBSsXmFa7QRFqGqh4UAyWJOR0cqxxY6Gp0WIsJxdDvsIywfXNMQnMCIlvjYcVFzwK2Px/6z8QdUSEVohLVpplVpULQKDssV3qQcr8SecMPIWpy+/cSzvhJ0Q6XgsJUNI1J1h9tG5nlN8QchDeVJzt/MnT1b6YNaj25F9daeHb0lZWPmI6GjtM6mDCi1bZbFgYS+txBnfDb9REbfeyHvJq4SpV1aUlyI2lIq+EJvabOZ5VRAcRmWl/s4fflxIcFUu3s5Fkt+XjkY7vyY7EWNLrny/zM3TI2v2U/NWHY6GI8/8s8Bmbwc+vbV1/75p8UevHloMGBFF/VuuB3kj0b9WVyfKNnMhCULidZKVSIwGk4O0lUc/gzPtJ8DU9TB91xz/nIV8GWVUCX1DE0gQiY+Lxo4m6A9R3oWGXoa6kwm6FJqn77pN6G4oN0d9JT3RyQM6zQw88IzM/LQqkLXeR9Tzg/ytpYulYXF9esVcspkTg+f1Lwm/zVBfy/0VKTpOj0JiO3fv+CXotenDQgLaaxjUXqkbDBjzohcZk5qxXdEXael5iU4N/MH"
end Pad
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. The single-pair expectation is unchanged by a new outer-class visitor.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 470000
attribute [local instance 10] Classical.propDecidable
namespace Pad
variable {q : ℕ}
proof_archive 1221 "hZOxTsMwEIb3PsU/xlIHCkyIggQSGxJCYkJV5NIrMU3t4Lg03hESKxI7z9Yn4Zy6IWrT0gzNf3c+299/cRkZS3OQnlyb0qX0iuQBZ1i9fwskJRy/XxmTs5AYs7iVdlbilXUFz/pGaZyKHviXZBUHKqw+f3DEBVnI+0aWck4cuLOmEDirV8Rd8YCwU0KV4wh3kKIRHmOBeulwqzycZ91ziLHnfrIoco85Sc1CaWcNFnjjd7vE41RpVWbhfmnryar+noQf9VxkY0naCMZ2o1F4QRFhHLM2IaVc4LQmc4hd5DbAOaoNtSB8N7NM5lM+h7MLQth3A6qACdTaiMS/SDs7mp02B1DfSWXbuDFDHpFb6Wiba4P9QNL3NZ+Uk81/e1h2FyV1mdHU6i+6ol78mRoS+yb9PnozwOrjKxZsO9jhzFLmszibA9w3uE/a7E9a47xVvwO5VHM2VTPox1DaLx0VfPtR96hzaeBOPM+ERUilT0Y/W0wXmm0dXjR21ZFoVYhfpr0wBG+EjG+UDP4m85zPW58GE3pSE/rf2EO+dtu6+brSPc/aR7c0ay12AqPeLw=="
end Pad
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. The irrelevant extra visitor changes none of the active or nearby population indices.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 430000
attribute [local instance 10] Classical.propDecidable
namespace Pad
variable {q : ℕ}
proof_archive 1574 "tZRNbtswEIX3PsUsLUAwkrgrtzLQBmg3/dsHBkGJlEVUIl2SiuOmOUBOkS66aIGeokfxSTokI0t0hKYFWq8oziNn3jdD24orzRvYqE1bUyuUhCmFBbyh+oOBjwlMBX69FBKe4LrC9Rz2t19AJLCYAP5ei0s+G57mV5ZLhjKagIDsgYDi7iKDfIfHjWg2oGS9g4sjWVpQzUgpast1iulnpm1IK8UlMW1RpCGJDxRKGvKJa5X6eg5bXleloiQlrQ1PnYRQxlYTe++ZFhaTEqssrY9cL6Db9ZrIVYKm4ig6HXHkNWmQ/CM7plJb+PljOu97sr/9CqeYGxgvBONjfgH4FZYBLifetdagyxrKVmInCGRLdzrfkYIabsC12LUo3Pvs6XJoyeO0uu3T9DQ1r+GaQt5jvIFr1hV6E4YHRWEKGCbJuxka7Ebj03/kPWEhrVYgcBUKFtAaIdeBlN/ZClth+DM4BM5fsP9Oz4SsYX/3De0HlMzbnDsAquFrur/77g862G54l768AYDjRjnhyotCjgoL64AELUdPpaOAYaWT49el8OuFsGHo/EWFMhZKcJQPAE5AJTGaLNIppDkygU6Sak7Zc3toXPQST2B6mJwkDp1GIV9ZFD8bxlcPTL/Sqt0E5+eqaZR8r0XBvf38EQCmopozr3+cQzQi2dhZxyYfozPQ/gYS+Y+Q3nKq7xlpZcwf0VFbaf4ay/BQzENv4cJF0+GfYdoV6EYbH8vkFw=="
end Pad
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Transfer a terminal layer to any lower load, retaining the same compact prices.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable
namespace Pad
variable {q t U : ℕ} {R : Fin 1 → ℕ} {T : Offer}
proof_archive 748 "pZJBTsMwEEX3PcVfxqKqQOwqlS1ddYFghVDkxEMdKbWJPaFF4gLcgzuw5yichAkJDWkLAiFvZub7+42sz5Z8oBW8o7SkGJFYTBFZO1O4JZLq6EThChe4VF/nVTvDdIbsYQQUjoNHBEudexc51Dn7IN3rSyd6aES9IpkBVt8T5o1deGJTk8yzRUIbJmdwDK+2zSm06p1hjWtZdtyKZG6gGfMPiTY6b+sBNIP5hrkMvr4bQlM5SaASRh3EnTeW/zAd6fA35EIcg+Ygfpe9T779GbyL3f/hTxh3mTEU8+axhCQaFd6engWzEyD+VXiMpKXwDjwGoY7NpYXmSUlpr60LtnL5EZmOhNlZt047i3WeCytFYXtJ6mSba6tG7w=="
end Pad
namespace Invoice.Fast.Card
variable {q t : ℕ} {Z : Sheet}
theorem lesser_far (o : Bits q) (a : Marks q) (e : q ≤ t) :
    cost (main t Z).offer.left.far true o a ≤ cost (main q Z).offer.left.far true o a := by
  unfold cost
  apply Fixed.mono
  change (front t Z).far 0 _ _ _ ≤ (front q Z).far 0 _ _ _
  rw [far,far]
  split_ifs
  · exact le_rfl
  · exact (view_lt _ _ _ _ _).le
  all_goals first | exact le_rfl | simp only [front] at *; omega
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Use the already verified load-28 first pair for the remaining loads.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 500000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
variable {q t : ℕ} {Z : Sheet}
proof_archive 1135 "nVPNitswEL7nKeZokyCanJbAUnahy0KhlEKhtCxClsdrEVuyJWWzybmX9t7zQumhfYLe+yh+ko7ktfNDemkwZGY0+ubn++RLNBZrcLWoKrTcKoeQKFjCjdKwSCFBslvovvwAT15JXlJYoz14+Jgyj86/C3cUXIK3a0xhOQH6PSe1Z5NgeQnZlvJE01RbcFJoblbkK+2tgRXsQEJDfikeEF5TzRVzaofT3VTGVtqA0LD5kHIb/ACjMYeSiq/92iIXmaHD5EHhhjtRI3DgafiSVbiwImMXjB0ZMhgyhe7pZ4XcW6EdVcZZwxbd0y8qlG25FA4diKN+pvO+I8r487vvJgtQgvUYGNfhVN2A0TTsp7iYWd/hTBqdc2y58jh7IzzLqDa2M1XwxlClwcjuQHiasvv6PcLho5DkT/4HWOM9iLuJP2a+p/aVsGGDHubE2wn342kbTmFTog2zudoYXxK1gYFDFSmg1ZdsOE8pNzca4T18gNKOEhhId7CJ3p7PtyJnOTqJOu+hDq6nYz4N6khT0hsbfSLheTsso8KnsXtr1s1pUKOwB60YojiDPEYsFoqqjpJIblkh7JCSwku+7/qKdvQirksa5yGpBb2h+ExMUaBlFRY+3o5vwPQ6uVGPmDOtgzb3UNfnoNp/Q4mzUP189bri1D/9QVKhc0TQMAI91+NQFkJXcD3Ko1DWeU7iS+jNQff525EsFhcnunAem8XFnLqJ0uil1QiVhyBO/gI="
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Share all four ordered full and excluded comparisons within a single scan.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 510000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
def four (f : Fin 2 → Fin 2 → Bool) := f 0 0 && f 0 1 && f 1 0 && f 1 1
theorem four_ok {f : Fin 2 → Fin 2 → Bool} (h : four f = true) (i j : Fin 2) :
    f i j = true := by
  simp only [four,Bool.and_eq_true] at h
  fin_cases i <;> fin_cases j
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  exact h.2
namespace Card
variable (M N : Card) (V : Sheet)
proof_archive 674 "dVHBSsNAFLz3K+aYQAjiMVDBgyJIe9DiRUrYJq8mNtlNdjdqLQUPHvwBf9Av8e22SRQxe8mbndk3b15Oa6y7qroRTZkjwYKMRTJlTGKDV2SYnmGtOu2REo+unsXa0+e485AnTmxBSlM9PpeqDQLiR+dxiymr2hCBa/L18QYDGzGUq7qUwpJxAJOs7iicgL+gYKbJhPTyeawRzOLRKvcOez4C5yLBZSlxGiLx+lmcKWPNYPLAdbOttkwQTVNt+0mc055HyIdr157vuC6l1eqYSMN1IZ4IF86hqOl8pbj6a6/v1csrrPCMK4+Ysm6gJDe5H1RRb0f4B52jlM9RtmQdvYjM+n34cJ0/STkKttKEzv64Ba2kTTle7FoX+fvnHrsF/90WRHZ/iDfwLLRYhD82ccLn1ybcasZ0/1GN+xvmdjOKfkiniQZ61HbKUh41otTXtI206ixFmZJ5uhaVoSU6U8oHFJNv"
end Card
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Track anonymous order averages with explicit integer rounding losses.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 610000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Ribbon
open Fixed (urn crop)
proof_archive 1783 "pVVJbtswFN37FH+pCYYVtEAQ1A06JMsiuy4Kl6AtyhI0UKAGOw0KdFEE7a4o0Bv0CD5HDuGT9POL1mA7q9qAKfFP7z3+T/PlUokGPop4HVVwNYc7HqvbHPbf/0x4a7uTcU4m3IP942/jPAlECA1PawFWDVdm19aO/kunhhl+XdCrT6tP72TywafoVcTVGsM5hmNyu01E9ShPrXL0tcI6hy3MX/fVtrYNHGaURPFqmALDXjgXn/mkioRUIjNFWCZzOXB7qKE51PoKVqT3f3zDMvuff4F7w1K0Zd4bKn01AfwY9By5aY/utdEYlvfoU8ZZATJP7+FTa/Vu460IpsiLiW3B88D7IpRkPAgW6C62fFVBWWcsFQwXaIlHxP0Dr6ZZnWpTu4QVMA18C9bynkohkjLO15CJjCmer8UUy0cIuNNimYo80CoUA8WbgeZjYkb5EiqNoMCTa19cjKEnG+aYyhlK4f6nEB4p7WmOKIG3f/xFiqCFBXFZqXg5lmol87UCFaakFsMvQkVBFCrR8a5kxdMR73NM2SG80LyorziSsy6dwu6oqM0ZDgiirBZjoi0PncUrI7kB3/XnFxAqmWm02nkEMZUboZ5t0IcNJPC0a43Yr5rHDF5BYhMPS+D7UT/2+Ddu4jztbOPatzoeoIdpncNpUlh/xsmJSs1R4pWSBSbYuE8797KXKOKNgJshonEjJU7TFZnReFGZZxvPd8agTBkUUIRxLkYTzs3Q0DleM3IjPG90nJ4WvJf63bf9rt/vvjvs+kPf9/1u63ty2LpJdR97MqcpXZCbzMSam85pB5CjaM1Rz81s72D08RDGxsT2jETUyV77q2eEynUPJwCAV3CDobwoEKa+Q/D+kCE7vUmKSafnzbTC66MEy9IBOie66kXRn4QAZhuPa2YbYnpOdTY9wXBIi3ORZZAsRgCOSpt4EwuJN36iDJdtjnboz2I6j9RqJ3Ql4lTXw+nf2Age2OQf"
end Invoice.Fast.Ribbon
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Propagate anonymous aggregate bounds through two passive binomial averages.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 500000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Ribbon
open Fixed (urn crop)
variable {a δ : ℕ} {u : ℕ → Point} {g : ℕ → ℕ}
proof_archive 1201 "lVTBjtMwEL33K+ZoJ1G1wKGrosKt4oQQHFe7kZs4iSG1g+NstisOsEIruK2Q+AM+Yb9jP6JfwoydKFRbJGilOGO/NzN+MxNXSWPlFmqlJTANCpaw//qTzwB/rCLr22dwCR7sv/8CB/vbH/TEdxVrb2WVsKUEAawDx/2RFY42ImAlgmN4uOcclt7nhC46DVfQImD1AjqrYRH2am/j4g85YFLeq6fDH74DpyQAxji90BHGgeUKNjvEKp13mVNG43kptbSiVtdKlwjulasQ8QmupTUUzfZw1pg+JTsxWqbbrj5/DvJKZA4qZNQytUUNbLMDs5Wl4J7edllG0Sv04bOrpYM1sFFEXN4YpR3l9B+3HXXSqNNf5FpEa8wqmLEPGT/ho4tjWi2iQ7UmK1BJP6bxjTT0bNJkU0udowPMdU1VYEMkfh4gsqC2QXGcFboF9lq4ucjzFHdwCTZKSXZYCke+FElK93kP1f7mCz1uRgkB9R62J7Wxe4gUUn1M9JQJfUh8mXq/oZaYiClS+dFDLHYDn7lhAsQltkgp00FxnIVjkxDGQCcHXa8ed736p64fYoZdFTpBTZ1wcryWI4uqd4Jx2MN9fMqnzm/VtgGj6x2cDdAkt6LHaye56TWtY2Hwta1MD08v2LNI8xUOEZAywzyEMcDOT/a3d0CVFW1rMqq+aBoMUJteWroWkhrTKqculdthBfz3hNIbrpbCq1AodVCd2VgYQqX+j6i3Qn+Q+fyds6qZZ9Y06cZ02Ih4PPsN"
end Invoice.Fast.Ribbon
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Route the inner order mean outside both passive draws.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 475000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Ribbon
open Fixed (urn crop)
proof_archive 1299 "jVSxjtNAEO3zFVPanBUFRAEnchKgXIkQlCisNt51vML2+nbXcUKNkOhoqK+hOPqT6PmA+4h8yc3s2j7nwiGcwpvZmTczb97Y5VIbWUKac7OWTF5AxOEU9l9+xBA1eHqrVeViOJ0APsELODQwhw0vGglR1lRgwcH8DBpTweNg2fr/+MKrGANmCDGH1Q5hrCpr0FWxgw8BL/FIybnaSjFFDCa3Na9EUjYFs02Z7L9+B3wzLgQTyjqjVkvEkVueOn+R6mptwGQFUGqGP0y+2oFR1XoiZAZC1i4fdYalYIyA6A1301Uh4TnwGGbAJ67nA9vGTjDgZakbYmAU7blw+jX5ZLywEjJsETGNriF68jEK+XhMHN7jJIP95RVPtvvLX3jbOz7AT8iReK/kldbF1Kdj2iRCt0jURdJKtc7pIAxv8U3MpNxKC6Pe0PbnNxE08TOs1rKvY4Z19JVTmXfWuCuFd7XoSjKcyBIai7RCFMblh8BC4zbXLZL4AoGQfCFTJWR8iBlP7a4sB5atdA4rRGpbuLk+1B1X5rzq2feMRznaOwneMddR20vQH0YU77/9BMPdKOJR1J7cXMf9HI9lfDDZqOkkHKCehuiTZ3/XM8bRAEzba5smAtxBjtacbyQsKK7QrTRIFXU670T74A7da2ismUBLSyAj1Q0NRsTpfPDbHCX7H8H+s4AOeZj8CIo0UGurnNoot8MwTxY9xA7t9mdpdEJL7Q+05WTl1up02bmGHc+7KbN+t9/x6hOK7z1+CuopNcFWKBNB13FH/7E8D+sZEvvxLIbvyWJyCw=="
end Invoice.Fast.Ribbon
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. A scalar certificate for a high-group order average.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 470000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Ribbon
open Fixed (all all_true)
variable (M G : Card)
proof_archive 1774 "rVSxbtswEN3zFTeSlhPYRVAUQV0gMQJPLroXgUBLtElHlhyJih3PXfoBnbN0aPd8Rz/CX9I7ihIltUk6FB4s0/fuHt97p1guYZvp1AATcIAILuD45RvHr0/29GICyzKFPRRgYPIB5md3ZWZkbH8vRVJIOD7+EMP98fEn4U9ibKiN3PT7TWBWQ0f4aUFHbWikZHSL1ScAIkmAfRTmTMQxzYUxt1wE8sC/ewX2oSgXtlLwuvhQFz9X3scdGmjkoQBUtUgksJ3UKwVjYLHcGkUIVgmE4tyLpMSSSs85VALsOedNG6jmbUqkkgsjfRvsY2WbVTDEGCWzHE+sJCgbUyhmpc8cyyZg8lJy0lnDutaZSXwSgQ7WcPz6nS6F2tvxkRL5SrZ5e57YgNv6LqeBp4QVwcjauHjAdmW6zJLYsREGFJ4pcS/hkkpQ6ZDIgQJWqGyH+PdEJRgjGrKNXAleA646gEsH0BXgVPwNct2BXDnIuoac6h6o0JutgCxNHuCztS+Ud8M4Fzv6dsbWj+gMPVZiDTEp4UHm2Q2UhU5XcN2YUuxQozC7fcGVCOKeK1EQv+5Kb910WuhYTrPCtFaOWjdrZ51zCev6BwNgs3YHv3lNB7t9AYzfenMTiXMwjj5V+E8nLK6opKJXXhhoWC7ohnS6ppOlzast4Mhi5G1lGu+vqKW2OkV2susQ1lIJOvR6lXYk6GrJ2Ip++thiwa8nOhrRLEdCWR71XpFtqroXsCY3dXBcbqYij1tKYkZusEDuRWT+IGgZldxxoZG6o0SbHd7fEe9dq2L9jqNTPnURSvwfQufeU8TMuWSyKbZ22WDPp44TNx+388G/5uvNuc+XX+JCGoMvVQEhBrBD6CUKrFm+2jqaJvurTssriiKL/Pb+Bg=="
end Invoice.Fast.Ribbon
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Charge the excluded and full anonymous columns from a single order summary.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 500000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Ribbon
variable (M G : Card)
proof_archive 1331 "rVM7bttAEO11ileSIqGIkoMAAhQgViy5UZA+MIg1OfzA1K7Mj231aXKA1G5SxH3OkUPoJJlZkfoYSRADIQsOZ3fevJl5U2dkSlohIQrNDZwME0QZRTdYYoEp6rIhF45GhJiPtp+/8h+xpb3Ii7H98g3Lwa2LSQ/83KmiIThJo1GhxvQtzLrOjZ4TIVFFRdBwloNcV3lMM1PV9truhBO4rgBaJOCs7xyChYbELo5jh/weYr3xiGlMcb1hgIIYFo7qKE/w0eS6lnMhF3b0ajNjf4vyN2ZQLWp6jDrFnwlh+/hd+cPt4xNHZuqOcCEBbJQqpTDKVJmSBZtiyE1tLDk2UjFSNn7+EGt05kLbnti+5shyYR4xb5mYjCljr2R0rjcwK0qV63JAla/WMLrY4NO+kf495WkW0u0VX6AHFdW46MWUoGpWK1Vunk2a039Q9UDFjP2iYbgYj3t1q60W+z/oa600FW0aScgTK6lQDxTv5WWHJWFdRQu04KfSkPFOMOfh72TzMqHuxXAS+Q+NOdICgtf9xB57kG9gv4H9t0cBv1IJb0Laqtt2od3V3eR3xVGHe/m8Mvy2Rbacw64l9t+D86bviF1ZKjVq1wvcV6N9705ENVNl3GH7sbnXLCtf5LJqis5k5YiZXNngneAKCsuk6Ai/E/BLaUPnOe88QeeZ7TzB4c77zhOcCt0KxD83phjYajl5KFPx8yS0DiGi1mu+O8+Z94C0adLMbk5MEc9MJsS7qXk3w6Puj8Vvd6v3Cw=="
end Invoice.Fast.Ribbon
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Apply the scalar aggregate to a front card.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 430000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Ribbon
open Pair54.Flow (force)
variable (M N G : Card) (V : Sheet)
proof_archive 1263 "hVSxbtswEN3zFTcFMqoQTaciRQq0BWoPcYaiyBIYAiWeJcISKZO0E3vqWPQnAnRqf8tf0jtSdpwgQZEhuuPj3bv3eFY4B6+7vkW4gO/oA1xcwnxlYAFbqODy4wnA3LoKIbuWQUilYCG83iJsRxFnCHOM8Kvy8WMqlmBGUCWoSuUAWgyw5kZ+1XXSbWBMZSpQ8ZDvlkRnTWXEcmUDKnhLf3PZeky0RnB6+iouuNUedqJoulK37euzVdaoxJdrvTDj+xFkU1E10tXo4RpuYpOBRjZIN6WD8b5paNA67GLjQpZ2zdJ62eGn+J1FQunGzYgplRsiok1wdmDWUMyVwZp2A7d8IU+d8oFggcucqdP/QoeUpgE4/UU6NeiRJ0HFWuNdwQyg2HfIy1aaRby3RWcLqpnreWGwhkYYG4oaZ08nsQvIeBISGy7ZWRrfxdhRHN2hjKLM7ucP8BByAinbaSMDKUcJgrE5o8gqqwlZNVgtSIvx/giyhsWqpIl9uPYzvfbAi1iFnLE+PPqSTg+iyr4nAafCyV4rnmCPw/jY0jF3o7NnHvQUN5L8msSHShhDD6xJdAZbD6QO4CsG9+KcYncHtzgDGeDqBTujS5HW/y2NRSaw+/WbC/WtDjFBgcH7ACVvIHcj/3rroZx9ALyX1TNI1GuAsc3lLGaOiA1PLFJrdN18RfT5lV6j+CaVvhdxy5nmEeNh0/kzljvsL2c+W9sKmUZiX3L3ZJRBsxaPfgrYJH4PNWRpB9/QDla8gsuzx8wZ7165AdthLdN7ShPvHv60KIKTxsNEnOdHwbvdw9+Tfw=="
end Invoice.Fast.Ribbon
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Split a single active-size check along the remaining passive population.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 410000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Fixed (all all_true)
open Pair54.Flow (force)
open Ranked.Strip (cycles)
def strip (_q : ℕ) (r : Bool) (t : Test) (n i j : ℕ) :=
  all (Nat.add n 1) fun a => force (Nat.sub n a) fun z =>
    all (cycles r a) fun x =>
      all (Nat.sub j i) fun b => force (Nat.add i b) (t ⟨a,x⟩ z)
variable {q n i : ℕ} {r : Bool} {t : Test}
proof_archive 748 "lVKxbsIwEN35ijcmAqJ2q1AzACrqgDp0rVDkGKdxm8TGMRC6NVv/o//QvZ/Cl/RilBQoS7Pk7t67d34+21QoI3KU1kgdvShZwNMYocD+4xM3PrwxZQ7FCgaWkCtIhLBmLfwe6PMmfygS3mpY9K/9lkgMzYztCN4RiFGIeEdSTOts53iRTJIg14aKsrBGIcMc95SlbCNwR2pZWBz6oHLxzAgq13FpkTWRzDVUQVpP7liDudyI4JEtZRUkynARidXggdmAWtqQLZdN+CaMiigeOGctp6kuwCzGmJzqG7Ud23/oc1U0/0ha4cpx5sgyibQqoRfdLbAsi9Rr55+R89Y+29fvjfeG4u5vfATG5+DkAF5UrZBWR6r1SaMb84vH53jc4Re1OVJOSbyLOCtFiSktjeMWkorfXxAV4/ZkWI1pO2t2PqiGV6ZqCz6UJOGeFkXt8ptnaLaMtt1wZN8jmh/yDnerm/V+AA=="
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Propose scalar order summaries, then emit the usual compact front price array.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
open Lean
proof_archive 1039 "lVLNattAEL77Kea4G/9g5QeCIS0JwaJgQfE1pGWiXTki0kpZre045176AD3n0kP7Wn6Szqx+LEMKrY202pn5Zub7ZpROoIoxQwsighmENlWyOWF2BZ/UxK4NqGIAkGkH+dpBQQ+5cnQ2fYEAgssL8iaFBQOpgbtZNHkeBvc1qHYIHH0dvUp2Z/igswoSzCoNpg2qw+IOPza9DPzj4hsuu9Xp6tFpRYUREurtBa4+dGF1YAKiAmoS9t9+SAZRxnXBIDYjQV6plm+hhwwuThKY0n8IfAb+DPzdu4hpF91oUDZyTEE86V1DCulKXGMQWbHVltoW5yenX1BKglvt1tbA/u0X9TTygKM3Zdu//R6obi6fkSYhwm42wlDmhpmwxbaiS4RO1gc1NeiJhRttccU6s1JISnWm2JtSNoWtOkyeu0/padXhXE+c60CQwwy5mL3gl29jSmHEeTM8O5MSzns3zyYu8hJjN7eFcf1dEzf0eW0t7lrDsmUkFvS1wG0lve6ihLxjHv7fsuq8dLsltdm45mxMMl6lCsKj9Q3e2d+/LibnUs2Gjc04HhytR5pQzv33n3AJ7lEbKP0sb+7U/cfJSrtbiCQsgAc6ZUi3XZpV7o9/foCE0gMO4U0tlVYOSdqIMrJQHKRg2QT+49r9AQ=="
elab "ribbonCard " src:ident reserve:ident scalarGrid:ident dst:ident q:num p:num m:num :
    command => do
  let name := (← getCurrNamespace) ++ src.getId
  let M : Grid := ⟨q.getNat,true,false,false,← loadGrid name⟩
  let L ← loadLaws false
  let R := ladder M p.getNat m.getNat
  let B := flights M
  let G := scalar M
  let N := compactFront M B R L p.getNat m.getNat G
  putReserve reserve.getId (R.toList.map Array.toList)
  post scalarGrid.getId G
  post dst.getId (complete M B L N)
theorem scalarCostCheck : key false 0 0 28 = 64 := by decide +kernel
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
-- 2026-12-19, Kasimir. Expand interval cuts as separate kernel decisions.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 700000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Lean
syntax "spans%[" num,* "]" : term
macro_rules
  | `(spans%[]) => `(by decide +kernel)
  | `(spans%[$b:num]) => `(part_join (b := $b) (by decide +kernel) (by decide +kernel))
  | `(spans%[$b:num, $rest:num,*]) =>
      `(part_join (b := $b) (by decide +kernel) (spans%[$rest,*]))
syntax "ranged%[" num,* "]" : term
macro_rules
  | `(ranged%[$rest:num,*]) => `(scanned_parts (spans%[$rest,*]))
theorem example_scan : scan 10 false (fun _ _ _ => true) = true :=
  ranged%[3,5,7,9]
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
noncomputable section
namespace Invoice.Fast.Card
open Pair54.Flow (force)
open Fixed (all)
section
variable (M : Card) (s t : Fin 2) (k l : Prefix)
proof_archive 808 "dVJLTsMwEN33FG8Zq1LETyAhygIQG1SEkDiAG09SN44TxWlaumYBB+AGSNyrJ2GcpE2KIIvIM29+780oihHJYkrS3iNQ0LjE9u1T4HIyAgxViBEs2HmvLU4EAsnvp5JivWZjcxANxHkZEYJpWEhdPtArFlgIxEuLGSbXHbzxAdo6rYjdClJw7qOsQqkUgq6Et7OlYRsOaWt73IRObwhaCA9VMD2U7iGBMs8rgeORaukVpP5hV/MT03AvgeOaKVflWI7QMY5wtau8ff9uTNObLTJuPWON7ccXzlDNyTZ6ZCxa7ekucm0r32HYwPMm4wh1M2em16RutDE8asT4cFQXSUN3+cr2ypwiYg1WpJM5LhD5Ljum+x5CNJUL6ZxM6IXRkotbZBg2wLO0Kanwlod0Xg+/MJ8/ud7fQKNSltfthNzBF0g7OPkNVw1sDjUe8NsNyFHD3e8edc/y/OAUjphxwn/+Gn17rL+fJsiZvOiuyC1nzLfdEN9il4lBSvJXiu12K5D4bj8="
end
section
variable (M N : Card) (i j : Fin 2)
proof_archive 1188 "jZLBTuMwEIbvPMV/ayxEBAIkFok99gQVl30AJ3Yqt46TOk7L9ryvsC/IkzCeNOu0FLS3xPPP7/E3v9IVyqZ3QftW+jBHtobFI169rsybQLbHDiUdvP/5K/D4dAG8SuPv7/K5bXZ51fhSI1vIkEulsM47s9fYC1S9g8PTz+/UdlDvBnVNanL/0r/rizMfi3wDJ1ALlIONGm2AVjptSeFhsOJih5DKwKY35ZoFmXbaL3+ToJK20wLXWGPPPf2041xPSD2WYGUveSu7Ti71r7bVfs6XxueVNFsvLhQTr1vtOhn0/wC3OkDSJ04xH2rFtDZCpdoJ7mJEVMziYk6qcqzK2fjg6F2xd77pm6AVcTTDY5lOMfsnWx7JVhE3yyIQmWTbcdK6t3R1XnqtTCDT4mAoJqcrmmnoF2xQNk4N8xb2MHi0qbAU6W+LrRAIvteHnaWGl/wo6AtORYTPxAU18m6CN9I+GxdXI4/28InYTco53yatTcl8iLlk3GdoF2NvndLF3T+u3FU9lMpp8E4e7y7rSxqZiItJNjOencPp2CJCpcvTcc3HkepRqIEIJ2XyExsGGunU5k2rufEdEaRdxplvI9oJNW4WSf0sJ+K7b5DcivNOHw=="
end
theorem mixedF_eq : mixedFirstF = mixedFirst ∧ mixedLastF = mixedLast :=
  ⟨rfl,rfl⟩
macro "mixK" : tactic => `(tactic|(simp only [← mixedF_eq.1, ← mixedF_eq.2]; decide +kernel))
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
