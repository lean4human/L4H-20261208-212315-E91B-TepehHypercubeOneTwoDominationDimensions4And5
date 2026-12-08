import Target

private def parityLabel (p : Bool) (i : Nat) : Nat :=
  2 * i + (p ^^ i.testBit 0 ^^ i.testBit 1 ^^ i.testBit 2).toNat

private def side (D : TepehCubeSubset 4) (p : Bool) : BitVec 8 :=
  BitVec.ofBoolListLE [D.getLsbD (parityLabel p 0), D.getLsbD (parityLabel p 1),
    D.getLsbD (parityLabel p 2), D.getLsbD (parityLabel p 3),
    D.getLsbD (parityLabel p 4), D.getLsbD (parityLabel p 5),
    D.getLsbD (parityLabel p 6), D.getLsbD (parityLabel p 7)]

private def sideNeighbors (S : BitVec 8) (v : Nat) : Nat :=
  (S.getLsbD v).toNat + (S.getLsbD (v ^^^ 1)).toNat +
    (S.getLsbD (v ^^^ 2)).toNat + (S.getLsbD (v ^^^ 4)).toNat

private def eligible (S : BitVec 8) (v : Nat) : Bool :=
  decide (2 ≤ sideNeighbors S v)

private def eligibleNeighbors (S : BitVec 8) (v : Nat) : Nat :=
  (eligible S v).toNat + (eligible S (v ^^^ 1)).toNat +
    (eligible S (v ^^^ 2)).toNat + (eligible S (v ^^^ 4)).toNat

-- Examine only the 256 subsets of one parity class, using the largest possible
-- set on the other side consistent with the requirement of two selected neighbors.
private theorem side_check : ∀ S : BitVec 8,
    (∀ v : Fin 8, 1 ≤ sideNeighbors S v.val) →
    (∀ v : Fin 8, 1 + (S.getLsbD v.val).toNat ≤ eligibleNeighbors S v.val) →
    4 ≤ S.cpop.toNat := by
  decide +kernel

private theorem side_count (D : TepehCubeSubset 4) :
    (side D false).cpop.toNat + (side D true).cpop.toNat = D.cpop.toNat := by
  simp only [side, BitVec.toNat_cpop]
  simp +ground only [BitVec.cpopNatRec_succ,
    BitVec.getLsbD_ofBoolListLE, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, parityLabel, Nat.zero_add]
  simp only [BitVec.cpopNatRec_zero_self]
  omega

private theorem side_constraint (D : TepehCubeSubset 4) (h : tepehCubeOneTwoDominates D)
    (p : Bool) (v : Fin 8) :
    1 + ((side D p).getLsbD v.val).toNat ≤ sideNeighbors (side D (!p)) v.val := by
  have hlab : parityLabel p v.val ∈ List.range (2 ^ 4) := by
    apply List.mem_range.mpr
    unfold parityLabel
    have hbit := Bool.toNat_le (p ^^ v.val.testBit 0 ^^ v.val.testBit 1 ^^ v.val.testBit 2)
    have hv := v.isLt
    omega
  have hv := of_decide_eq_true (List.all_eq_true.mp h _ hlab)
  have hv' : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨
      v.val = 4 ∨ v.val = 5 ∨ v.val = 6 ∨ v.val = 7 := by omega
  cases p <;> rcases hv' with hval | hval | hval | hval | hval | hval | hval | hval <;>
    simp only [hval, side, sideNeighbors, tepehCubeSelectedNeighbors, List.range_succ,
      List.range_zero, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, BitVec.getLsbD_ofBoolListLE, List.getD] at hv ⊢ <;>
    simp +ground only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      parityLabel, Nat.zero_add, Nat.add_zero] at hv ⊢ <;>
    omega

private theorem side_lower (S T : BitVec 8)
    (hS : ∀ v : Fin 8, 1 + (S.getLsbD v.val).toNat ≤ sideNeighbors T v.val)
    (hT : ∀ v : Fin 8, 1 + (T.getLsbD v.val).toNat ≤ sideNeighbors S v.val) :
    4 ≤ S.cpop.toNat := by
  have hbit (v : Nat) (hv : v < 8) : (T.getLsbD v).toNat ≤ (eligible S v).toNat := by
    have hn := hT ⟨v, hv⟩
    change 1 + (T.getLsbD v).toNat ≤ sideNeighbors S v at hn
    unfold eligible
    cases hb : T.getLsbD v
    · simp
    · have htwo : 2 ≤ sideNeighbors S v := by simpa [hb] using hn
      simp [htwo]
  apply side_check S (fun v => by specialize hT v; omega)
  intro v
  have hshift : ∀ j : Fin 8, (j.val ^^^ 1) < 8 ∧ (j.val ^^^ 2) < 8 ∧ (j.val ^^^ 4) < 8 := by
    decide
  have h0 := hbit v.val v.isLt
  have h1 := hbit _ (hshift v).1
  have h2 := hbit _ (hshift v).2.1
  have h4 := hbit _ (hshift v).2.2
  have hv := hS v
  unfold sideNeighbors at hv
  unfold eligibleNeighbors
  omega

private theorem q4_lower (D : TepehCubeSubset 4) (h : tepehCubeOneTwoDominates D) :
    8 ≤ D.cpop.toNat := by
  have he := side_constraint D h false
  have ho := side_constraint D h true
  have h1 := side_lower _ _ he ho
  have h2 := side_lower _ _ ho he
  rw [← side_count D]
  omega

private theorem sum_map_le {l : List Nat} {f g : Nat → Nat}
    (h : ∀ v ∈ l, f v ≤ g v) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simpa only [List.map_cons, List.sum_cons] using
      Nat.add_le_add (h a (List.mem_cons_self ..))
        (ih (fun v hv => h v (List.mem_cons_of_mem a hv)))

private theorem cpop_eq_sum {w : Nat} (D : BitVec w) (n : Nat) :
    D.cpopNatRec n 0 = ((List.range n).map fun v => (D.getLsbD v).toNat).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_eq, ih, List.range_succ,
      List.map_append, List.sum_append]
    simp

-- Sum the required number of selected neighbors over the 32 vertices.
private theorem sum_requirements (D : TepehCubeSubset 5) :
    ((List.range 32).map fun v => 1 + (D.getLsbD v).toNat).sum =
      32 + D.cpop.toNat := by
  rw [BitVec.toNat_cpop, cpop_eq_sum]
  simp only [List.range_succ, List.range_zero, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.zero_add]
  omega

-- Each selected vertex contributes once for each of the five coordinate flips.
private theorem sum_neighbors (D : TepehCubeSubset 5) :
    ((List.range 32).map fun v => tepehCubeSelectedNeighbors D v).sum =
      5 * D.cpop.toNat := by
  rw [BitVec.toNat_cpop, cpop_eq_sum]
  simp only [tepehCubeSelectedNeighbors, List.range_succ, List.range_zero, List.map_append,
    List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, Nat.zero_add]
  simp +ground only
  omega

private theorem q5_lower (D : TepehCubeSubset 5) (h : tepehCubeOneTwoDominates D) :
    8 ≤ D.cpop.toNat := by
  have hcount := sum_map_le (l := List.range 32) fun v hv =>
    of_decide_eq_true (List.all_eq_true.mp h v hv)
  rw [sum_requirements, sum_neighbors] at hcount
  omega

theorem wishpool_solution : wishpool_target_prop :=
  ⟨⟨⟨0xff, by decide, by decide⟩, q4_lower⟩,
   ⟨⟨0xf000000f, by decide, by decide⟩, q5_lower⟩⟩
