import Q484.Crystal.TraceTransportOverlapPoints

namespace Q484.Crystal

variable {U V S L M : Type*} [CommRing U] [CommRing V] [CommRing S]
    [Algebra U S] [Algebra V S] {I : Ideal U} {J : Ideal V} {K : Ideal S}

theorem trace_transport_overlap_power (lu : I.map (algebraMap U S) ≤ K)
    (q : ℕ) (x X : U) (e : Ideal.Quotient.mk I X = Ideal.Quotient.mk I (x^q)) :
    Ideal.Quotient.mk K (algebraMap U S X) = Ideal.Quotient.mk K ((algebraMap U S x)^q) := by
  apply Ideal.Quotient.eq.mpr
  rw [← map_pow, ← map_sub]
  exact lu (Ideal.mem_map_of_mem _ (Ideal.Quotient.eq.mp e))

theorem trace_transport_overlap_residue
    (lu : I.map (algebraMap U S) ≤ K) (lv : J.map (algebraMap V S) ≤ K)
    (q : ℕ) (x y : U) (t z : V)
    (ct : algebraMap V S t = algebraMap U S x * algebraMap V S z)
    (X Y : L → U) (T Z : M → V)
    (left : ∀ i, Ideal.Quotient.mk I (X i) = Ideal.Quotient.mk I (x^q) ∧
      Ideal.Quotient.mk I (Y i) = Ideal.Quotient.mk I (y^q))
    (right : ∀ j, Ideal.Quotient.mk J (T j) = Ideal.Quotient.mk J (t^q) ∧
      Ideal.Quotient.mk J (Z j) = Ideal.Quotient.mk J (z^q)) :
    (∀ i, Ideal.Quotient.mk K (algebraMap U S (X i)) = Ideal.Quotient.mk K ((algebraMap U S x)^q) ∧
      Ideal.Quotient.mk K (algebraMap U S (Y i)) = Ideal.Quotient.mk K ((algebraMap U S y)^q)) ∧
    (∀ j, Ideal.Quotient.mk K (algebraMap V S (T j)) =
        Ideal.Quotient.mk K ((algebraMap U S x * algebraMap V S z)^q) ∧
      Ideal.Quotient.mk K (algebraMap V S (Z j)) = Ideal.Quotient.mk K ((algebraMap V S z)^q)) := by
  rw [← ct]
  exact ⟨fun i => ⟨trace_transport_overlap_power lu q _ _ (left i).1,
    trace_transport_overlap_power lu q _ _ (left i).2⟩,
    fun j => ⟨trace_transport_overlap_power lv q _ _ (right j).1,
      trace_transport_overlap_power lv q _ _ (right j).2⟩⟩

variable {R : Type*} [CommRing R] [Algebra R U] [Algebra R V] [Algebra R S]
    [IsScalarTower R U S] [IsScalarTower R V S]

theorem trace_transport_overlap_residue_equations (W : WeierstrassCurve.Affine R)
    (lu : I.map (algebraMap U S) ≤ K) (lv : J.map (algebraMap V S) ≤ K)
    (q : ℕ) (x y : U) (t z : V)
    (ct : algebraMap V S t = algebraMap U S x * algebraMap V S z)
    (X Y : L → U) (T Z : M → V)
    (bu : ∀ i, (W.map (algebraMap R U)).Equation (X i) (Y i))
    (bv : ∀ j, pdInfinityEq W (T j) (Z j) = 0)
    (left : ∀ i, Ideal.Quotient.mk I (X i) = Ideal.Quotient.mk I (x^q) ∧
      Ideal.Quotient.mk I (Y i) = Ideal.Quotient.mk I (y^q))
    (right : ∀ j, Ideal.Quotient.mk J (T j) = Ideal.Quotient.mk J (t^q) ∧
      Ideal.Quotient.mk J (Z j) = Ideal.Quotient.mk J (z^q)) :
    (∀ i, (W.map (algebraMap R S)).Equation (algebraMap U S (X i)) (algebraMap U S (Y i)) ∧
      Ideal.Quotient.mk K (algebraMap U S (X i)) = Ideal.Quotient.mk K ((algebraMap U S x)^q) ∧
      Ideal.Quotient.mk K (algebraMap U S (Y i)) = Ideal.Quotient.mk K ((algebraMap U S y)^q)) ∧
    (∀ j, pdInfinityEq (W.map (algebraMap R S)) (algebraMap V S (T j)) (algebraMap V S (Z j)) = 0 ∧
      Ideal.Quotient.mk K (algebraMap V S (T j)) =
        Ideal.Quotient.mk K ((algebraMap U S x * algebraMap V S z)^q) ∧
      Ideal.Quotient.mk K (algebraMap V S (Z j)) = Ideal.Quotient.mk K ((algebraMap V S z)^q)) := by
  obtain ⟨hl,hr⟩ := trace_transport_overlap_residue lu lv q x y t z ct X Y T Z left right
  refine ⟨fun i => ⟨?_, hl i⟩, fun j => ⟨?_, hr j⟩⟩
  · rw [WeierstrassCurve.Affine.equation_iff']
    simpa only [WeierstrassCurve.Affine.map, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
      WeierstrassCurve.map_a₆, map_add, map_sub, map_mul, map_pow, map_zero,
      ← IsScalarTower.algebraMap_apply R U S] using congrArg (algebraMap U S)
        ((W.map (algebraMap R U)).equation_iff' _ _ |>.mp (bu i))
  · simpa only [pdInfinityEq, WeierstrassCurve.Affine.map, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
      WeierstrassCurve.map_a₆, Algebra.algebraMap_self_apply, map_add, map_sub,
      map_mul, map_pow, map_zero, ← IsScalarTower.algebraMap_apply R V S]
      using congrArg (algebraMap V S) (bv j)

end Q484.Crystal
