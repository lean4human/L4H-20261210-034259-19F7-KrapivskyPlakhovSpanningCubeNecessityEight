import Mathlib

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

private abbrev Vertex := Fin 8
private abbrev State := Vertex → ℝ
private abbrev Edge (G : SimpleGraph Vertex) := G.edgeSet
private abbrev Tape (G : SimpleGraph Vertex) := ℕ → Fin 12 → Edge G

private instance (G : SimpleGraph Vertex) : MeasurableSpace (Edge G) := ⊤
private instance (G : SimpleGraph Vertex) : MeasurableSingletonClass (Edge G) :=
  ⟨fun _ => trivial⟩

/-- General position as in equation (3) of the paper. -/
private def GeneralPosition (x : State) : Prop :=
  ∀ z : Vertex → ℤ, (∑ i, z i) = 0 → (∑ i, (z i : ℝ) * x i) = 0 → ∀ i, z i = 0

private abbrev CubeVertex : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool × CubeVertex n

/-- Two bit strings are adjacent when they differ in exactly one coordinate. -/
private def cubeAdjacent : (n : ℕ) → CubeVertex n → CubeVertex n → Prop
  | 0, _, _ => False
  | n + 1, (b, x), (c, y) => (b = c ∧ cubeAdjacent n x y) ∨ (b ≠ c ∧ x = y)

private def HasSpanningCube (G : SimpleGraph Vertex) : Prop :=
  ∃ f : CubeVertex 3 ≃ Vertex, ∀ u v, cubeAdjacent 3 u v → G.Adj (f u) (f v)

private noncomputable def updatePair (a b : Vertex) (x : State) (v : Vertex) : ℝ :=
  if v = a ∨ v = b then (x a + x b) / 2 else x v

private noncomputable def average (e : Sym2 Vertex) : State → State :=
  Sym2.lift ⟨updatePair, fun a b => by
    funext x v
    simp only [updatePair, or_comm, add_comm]⟩ e

private def draw {G : SimpleGraph Vertex} (ω : Tape G) (n : ℕ) : Edge G :=
  ω (Nat.divModEquiv 12 n).1 (Nat.divModEquiv 12 n).2

private noncomputable def run {G : SimpleGraph Vertex} (ω : Tape G) (x : State) : ℕ → State
  | 0 => x
  | n + 1 => average (draw ω n).val (run ω x n)

private def ReachesConsensus {G : SimpleGraph Vertex} (x : State) (ω : Tape G) : Prop :=
  ∃ n : ℕ, ∀ v : Vertex, run ω x n v = run ω x n 0

open scoped Classical

private noncomputable def edgeLaw (G : SimpleGraph Vertex) : Measure (Edge G) :=
  uniformOn Set.univ

/-- The independent uniform edge draws are indexed in blocks of twelve. -/
private noncomputable def tapeLaw (G : SimpleGraph Vertex) : Measure (Tape G) :=
  Measure.infinitePi (fun _ : ℕ => Measure.infinitePi (fun _ : Fin 12 => edgeLaw G))

/-- The eight-vertex necessity clause of the Krapivsky–Plakhov conjecture. -/
def wishpool_target_prop : Prop :=
  ∀ (G : SimpleGraph Vertex), G.Connected → ¬ HasSpanningCube G →
    ∀ x : State, GeneralPosition x → tapeLaw G {ω | ReachesConsensus x ω} = 0
