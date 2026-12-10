import Mathlib

open MeasureTheory Matrix
open scoped BigOperators Matrix

/-- The real off-diagonal entry of the fully symmetric state. All subtractions
in the source formula are in ℝ, including those involving the mode count. -/
noncomputable def CamargoNishidaLargeSqueezing.eMinus (a : ℝ) (N : ℕ) : ℝ :=
  ((a ^ 2 - 1) * ((N : ℝ) - 2) -
      Real.sqrt (a ^ 2 - 1) *
        Real.sqrt ((a ^ 2 - 1) * (N : ℝ) ^ 2 + 4 * ((N : ℝ) - 1))) /
    (2 * a * ((N : ℝ) - 1))

/-- The fully symmetric matrix on a finite coordinate index. The physical
mode count is N; in applications it is the cardinality of the index. -/
noncomputable def CamargoNishidaLargeSqueezing.symmetricMatrix {ι : Type*} [DecidableEq ι] (a : ℝ) (N : ℕ) :
    Matrix ι ι ℝ :=
  fun i j => if i = j then a else CamargoNishidaLargeSqueezing.eMinus a N


/-- The density kernel of a pure real Gaussian state with precision M. -/
noncomputable def CamargoNishidaLargeSqueezing.gaussianKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (q q' : ι → ℝ) : ℝ :=
  Real.sqrt (Matrix.det (Real.pi⁻¹ • M)) *
    Real.exp (-(q ⬝ᵥ (M *ᵥ q) + q' ⬝ᵥ (M *ᵥ q')) / 2)

/-- A coordinate is a party label together with a local mode label. -/
abbrev CamargoNishidaLargeSqueezing.Mode (parties : List ℕ) :=
  Σ k : Fin parties.length, Fin (parties.get k)

/-- The fully symmetric state in party coordinates. -/
noncomputable def CamargoNishidaLargeSqueezing.partyMatrix (a : ℝ) (parties : List ℕ) :
    Matrix (CamargoNishidaLargeSqueezing.Mode parties) (CamargoNishidaLargeSqueezing.Mode parties) ℝ :=
  CamargoNishidaLargeSqueezing.symmetricMatrix a parties.sum

/-- The primed coordinate of party k in replica i is the unprimed
coordinate of replica g_k(i), with the same local mode label. -/
noncomputable def CamargoNishidaLargeSqueezing.primed {R : Type*} (parties : List ℕ)
    (g : Fin parties.length → Equiv.Perm R)
    (x : R → CamargoNishidaLargeSqueezing.Mode parties → ℝ) (i : R) : CamargoNishidaLargeSqueezing.Mode parties → ℝ :=
  fun p => x (g p.1 i) p

/-- The twisted replica contraction as a real Lebesgue integral. -/
noncomputable def CamargoNishidaLargeSqueezing.Z {R : Type*} [Fintype R] (parties : List ℕ)
    (M : Matrix (CamargoNishidaLargeSqueezing.Mode parties) (CamargoNishidaLargeSqueezing.Mode parties) ℝ)
    (g : Fin parties.length → Equiv.Perm R) : ℝ :=
  ∫ x : R → CamargoNishidaLargeSqueezing.Mode parties → ℝ,
    ∏ i : R, CamargoNishidaLargeSqueezing.gaussianKernel M (x i) (CamargoNishidaLargeSqueezing.primed parties g x i)

/-- The replica torus for three parties. -/
abbrev CamargoNishidaLargeSqueezing.Replica3 (n : ℕ) := Fin n × Fin n

/-- Increment the first coordinate: consecutive cycles in the source. -/
noncomputable def CamargoNishidaLargeSqueezing.g_A (n : ℕ) : Equiv.Perm (CamargoNishidaLargeSqueezing.Replica3 n) :=
  Equiv.prodCongr (finRotate n) (Equiv.refl (Fin n))

/-- Increment the second coordinate: cycles with source stride n. -/
noncomputable def CamargoNishidaLargeSqueezing.g_B (n : ℕ) : Equiv.Perm (CamargoNishidaLargeSqueezing.Replica3 n) :=
  Equiv.prodCongr (Equiv.refl (Fin n)) (finRotate n)

/-- The third party has no twist. -/
noncomputable def CamargoNishidaLargeSqueezing.g_C (n : ℕ) : Equiv.Perm (CamargoNishidaLargeSqueezing.Replica3 n) := Equiv.refl _

noncomputable def CamargoNishidaLargeSqueezing.twists3 (n : ℕ) : Fin 3 → Equiv.Perm (CamargoNishidaLargeSqueezing.Replica3 n) :=
  fun k => if k = 0 then CamargoNishidaLargeSqueezing.g_A n else if k = 1 then CamargoNishidaLargeSqueezing.g_B n else CamargoNishidaLargeSqueezing.g_C n

/-- The tripartite replica integral has n² copies. -/
noncomputable def CamargoNishidaLargeSqueezing.Z3 (n NA NB NC : ℕ) (a : ℝ) : ℝ :=
  CamargoNishidaLargeSqueezing.Z [NA, NB, NC] (CamargoNishidaLargeSqueezing.partyMatrix a [NA, NB, NC]) (CamargoNishidaLargeSqueezing.twists3 n)

/-- For two parties the first is cycled and the second is untwisted. -/
noncomputable def CamargoNishidaLargeSqueezing.twists2 (n : ℕ) : Fin 2 → Equiv.Perm (Fin n) :=
  fun k => if k = 0 then finRotate n else Equiv.refl _

noncomputable def CamargoNishidaLargeSqueezing.Z2 (n NL NR : ℕ) (a : ℝ) : ℝ :=
  CamargoNishidaLargeSqueezing.Z [NL, NR] (CamargoNishidaLargeSqueezing.partyMatrix a [NL, NR]) (CamargoNishidaLargeSqueezing.twists2 n)

/-- Sₙ⁽³⁾ includes the factor 1/n and the n²-th power of Z₁. -/
noncomputable def CamargoNishidaLargeSqueezing.S3 (n NA NB NC : ℕ) (a : ℝ) : ℝ :=
  (1 / (1 - (n : ℝ))) * (1 / (n : ℝ)) *
    Real.log (CamargoNishidaLargeSqueezing.Z3 n NA NB NC a / (CamargoNishidaLargeSqueezing.Z3 1 NA NB NC a) ^ (n ^ 2))

/-- Sₙ⁽²⁾ includes the n-th power of Z₁. -/
noncomputable def CamargoNishidaLargeSqueezing.S2 (n NL NR : ℕ) (a : ℝ) : ℝ :=
  (1 / (1 - (n : ℝ))) * Real.log (CamargoNishidaLargeSqueezing.Z2 n NL NR a / (CamargoNishidaLargeSqueezing.Z2 1 NL NR a) ^ n)

/-- Genuine tripartite multi-entropy subtracts half the three bipartite entropies. -/
noncomputable def CamargoNishidaLargeSqueezing.GM3 (n NA NB NC : ℕ) (a : ℝ) : ℝ :=
  CamargoNishidaLargeSqueezing.S3 n NA NB NC a -
    (1 / 2) * (CamargoNishidaLargeSqueezing.S2 n (NA + NB) NC a + CamargoNishidaLargeSqueezing.S2 n (NB + NC) NA a +
      CamargoNishidaLargeSqueezing.S2 n (NC + NA) NB a)

/-- The large-squeezing conjecture for every replica order and positive tripartition. -/
def wishpool_target_prop : Prop :=
  ∀ (n NA NB NC : ℕ), 2 ≤ n → 0 < NA → 0 < NB → 0 < NC →
    Asymptotics.IsEquivalent Filter.atTop (CamargoNishidaLargeSqueezing.GM3 n NA NB NC)
      (fun a : ℝ => ((2 - (n : ℝ)) / (2 * (n : ℝ))) * Real.log a)
