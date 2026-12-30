/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Assay.SeedTree
public import Assay.Sigma.Basic
public import Assay.Sigma.Parallel
public import Assay.Sigma.FixedWeight
public import Assay.Sigma.MultiKey
public import Assay.Sigma.Canonical
public import Assay.Sigma.CanonicalMultiKey
public import Assay.Signature
public import Assay.MultiTarget
public import Assay.MultiRound
public import Assay.MultiRound.Vole
public import Assay.MultiRound.ResponseVole
public import Assay.MultiRound.Padding
public import Assay.MultiRound.Reparse
public import Assay.RandomOracle.ExtraQueries
public import Assay.RandomOracle.Commuting
public import Assay.RandomOracle.CommutingOn
public import Assay.RandomOracle.Routing
public import Assay.RandomOracle.RoutingSide
public import Assay.RandomOracle.EqualFibres
public import Assay.RandomOracle.StatefulCma
public import Assay.RandomOracle.ChosenMessage
public import Assay.RandomOracle.Salt
public import Assay.RandomOracle.SignerHop
public import Assay.RandomOracle.Overlay
public import Assay.RandomOracle.RetrySalt
public import Assay.RandomOracle.RetryAccept
public import Assay.RandomOracle.CacheCollision
public import Assay.RandomOracle.Sampling
public import Assay.RandomOracle.ChallengeOracle
public import Assay.RandomOracle.KeyedGenerator
public import Assay.RandomOracle.KeyedTree
public import Assay.RandomOracle.KeyedTreeShift
public import Assay.RandomOracle.DerivationOverlap
public import Assay.RandomOracle.FreshDerivations
public import Assay.RandomOracle.TableOracle
public import Assay.RandomOracle.RepeatFlag
public import Assay.RandomOracle.FreshTable
public import Assay.RandomOracle.CachedRun
public import Assay.RandomOracle.IdealCipher
public import Assay.RandomOracle.IdealCipherCommutes
public import Assay.RandomOracle.IdealCipherSplit
public import Assay.RandomOracle.IdealCipherSwitch
public import Assay.RandomOracle.IdealCipherBeside
public import Assay.RandomOracle.CmaUntilBad
public import Assay.RandomOracle.CmaInline
public import Assay.RandomOracle.WriteOnlyDraws
public import Assay.RandomOracle.KeyHandles
public import Assay.RandomOracle.FreshRegion
public import Assay.RandomOracle.TracedRun
public import Assay.RandomOracle.RunGrowth
public import Assay.RandomOracle.LogTriple
public import Assay.RandomOracle.Embed
public import Assay.SyncEncoding
public import Assay.SyncHierarchy

/-!
# Group-action signatures

Import file of the group-action identification and signature schemes of `Assay`, on VCVio.
They are kept apart from `Assay.Reductions`, which builds without VCVio.

* `Assay.Sigma.Basic` — the group-action Σ-protocol and its properties.
* `Assay.Sigma.Parallel` — VCVio's parallel-repetition results
  (`VCVio.CryptoFoundations.SigmaProtocol.Parallel`, `.SpecialHVZK`) restated
  for the Σ-protocol `SigmaProtocol.parallel σ t`.
* `Assay.Sigma.FixedWeight` — LESS-style fixed-weight challenge sets,
  for one key and for several keys.
* `Assay.Sigma.MultiKey` — the multi-key protocol (challenge in
  `Fin s`), its honest and multi-target relations, and relabelling.
* `Assay.Sigma.Canonical` — the protocol modulo a second, commuting
  action `H`: commitments are canonical forms under `H`.
* `Assay.Signature` — the `t`-round Fiat–Shamir signatures (one key,
  `s` keys, and modulo `H`), their fixed-weight variants, and their EUF-CMA
  bounds.
* `Assay.MultiTarget` — the random self-reduction from the two-key
  problem to the multi-target problem, and the multi-key bounds restated on
  the two-key problem.
* `Assay.MultiRound` — multi-round Fiat–Shamir signatures (the shape of
  VOLE-in-the-head and MPC-in-the-head schemes): forgery without signing
  queries bounded by key recovery through VCVio's straight-line extractor.
* `Assay.SyncEncoding` — a synchronized (stateful) signature scheme on encodings of another's
  keys and signatures: its strong unforgeability advantage is at most the other's, for the
  adversary that decodes.
* `Assay.SyncHierarchy` — two-level synchronized signatures, an outer scheme certifying the
  inner public key of each of its epochs (the shape of HSS): strong unforgeability is bounded by
  the outer scheme's plus the inner scheme's at every outer epoch, for named reductions.
-/
