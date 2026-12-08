import Mathlib.Data.List.Basic

/-- Bit `v` records membership of the vertex with binary label `v`. -/
abbrev TepehCubeSubset (d : Nat) := BitVec (2 ^ d)

/-- Count selected open neighbors by flipping each of the `d` coordinates. -/
def tepehCubeSelectedNeighbors {d : Nat} (D : TepehCubeSubset d) (v : Nat) : Nat :=
  ((List.range d).map fun i => (D.getLsbD (v ^^^ (1 <<< i))).toNat).sum

/-- A vertex needs one selected neighbor plus one more if it is itself selected. -/
def tepehCubeOneTwoDominates {d : Nat} (D : TepehCubeSubset d) : Bool :=
  (List.range (2 ^ d)).all fun v =>
    decide (1 + (D.getLsbD v).toNat ≤ tepehCubeSelectedNeighbors D v)

/-- The exact minimum combines attainment and a lower bound for every feasible set. -/
def tepehCubeExact (d n : Nat) : Prop :=
  (∃ D : TepehCubeSubset d, tepehCubeOneTwoDominates D ∧ D.cpop.toNat = n) ∧
  ∀ D : TepehCubeSubset d, tepehCubeOneTwoDominates D → n ≤ D.cpop.toNat

/-- The exact (1,2)-domination numbers in the first two blank cells along this diagonal. -/
def wishpool_target_prop : Prop :=
  tepehCubeExact 4 8 ∧ tepehCubeExact 5 8
