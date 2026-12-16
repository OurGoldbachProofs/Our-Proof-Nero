import Q484.Main.SelectedRows
import Q484.Mixed.ProjectionSum
import Q484.Mixed.ReceivingVector

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Mixed
open Q484.Geometry Q484.Division Q484.Readout Q484.Projection.ProjectiveChart Q484.Local Q484.Main

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {K L : Type} [Field K] [NumberField K] [NontriviallyNormedField L]
    [CharZero L] [Algebra K L] {A : AbelianVariety K} (E : VectorExtension A)
    {I : Type} [Fintype I] (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]

theorem bad_fraction [IsAlgClosed L] (fw : geometricIntersectionInput K L)
    (i : I) (hn : Nonempty (f ⁻¹ᵁ U K i)) (g : ℕ) (hg : 0 < g)
    (hdim : Module.finrank K (lieSpace A.variety A.origin) = g) :
    ∃ C : ℕ, ∀ {d N : ℕ} [NeZero N] (_ : d = 2*g) {D T : Type} [Field D]
      [Algebra K D] [CharZero D] [Fintype T] (σ : D →ₐ[K] L)
      (label : (Fin d ⊕ T → ZMod N) →+ vectorPoints E T D)
      {G : Type} [AddCommGroup G] (expE : (Fin d → ℂ) →+ G),
      (∀ z, expE z = 0 ↔ ∀ a, ∃ n : ℤ, z a = n) →
      ∀ k : E.ambientPoints D →+ G, Function.Injective k →
      (∀ w, k (label w).1 = periodValue expE N (fun a => w (.inl a))) →
      ∀ u : Fin d ⊕ T → ZMod N, ∃ B : Finset (Fin d ⊕ T → ZMod N),
        B.card * N^2 ≤ 2*C * Nat.card (Fin d ⊕ T → ZMod N) ∧
        ∀ x ∉ B,
          inChart ((projectAmbient E L (receivingPoints E σ (label x).1)).toMul.left ≫ f) i ∧
          inChart ((projectAmbient E L (receivingPoints E σ (label (x + u)).1)).toMul.left ≫ f) i := by
  obtain ⟨C,hC⟩ := receivingLabels fw A f i hn g hg hdim
  refine ⟨C,?_⟩
  intro d N inst hd D T _ _ _ _ σ label G _ expE ker k ki hl u
  let liftA : (Fin d → ZMod N) →+ (Fin d ⊕ T → ZMod N) := {
    toFun := fun a => Sum.elim a 0
    map_zero' := by funext j; cases j <;> rfl
    map_add' := by intro a b; funext j; cases j <;> simp }
  let pureLabel : (Fin d → ZMod N) →+ E.ambientPoints D :=
    (AddMonoidHom.fst _ _).comp (label.comp liftA)
  have hi : Function.Injective pureLabel := by
    intro a b h
    exact (same_projection E label expE ker k ki hl (liftA a) (liftA b)).mp
      (congrArg (E.project _) h)
  have one (v : Fin d ⊕ T → ZMod N) :
      ∃ B : Finset (Fin d → ZMod N), B.card ≤ C * N^(2*(g-1)) ∧
      ∀ x : Fin d ⊕ T → ZMod N, (fun a => x (.inl a)) ∉ B →
        inChart ((projectAmbient E L (receivingPoints E σ (label (x + v)).1)).toMul.left ≫ f) i := by
    let y := receivingPoints E σ (label v).1
    have hy : N • E.project (Over.mk (fieldSpecMap K L)) y = 0 := by
      have ht : N • (label v).1 = 0 := congrArg Prod.fst (kummer_label_torsion label v)
      unfold y
      rw [← map_nsmul, ← map_nsmul, ht, map_zero, map_zero]
    refine ⟨_,hC N E pureLabel σ y hi hy,?_⟩
    intro x hx
    by_contra h
    apply hx
    letI : DecidableEq (Fin d) := fun a b => Classical.propDecidable (a = b)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    have he : pureLabel (fun a => x (.inl a)) = (label x).1 := by
      apply ki
      change k (label (liftA (fun a => x (.inl a)))).1 = _
      exact (hl _).trans (hl x).symm
    unfold receivingTranslate y
    rw [he, add_comm, ← map_add]
    rw [map_add label] at h
    exact h
  obtain ⟨B,hB,h0⟩ := one 0
  obtain ⟨B',hB',hu⟩ := one u
  let e : ((Fin d → ZMod N) × (T → ZMod N)) ≃ (Fin d ⊕ T → ZMod N) := {
    toFun := fun w => Sum.elim w.1 w.2
    invFun := fun w => (w ∘ Sum.inl, w ∘ Sum.inr)
    left_inv := fun _ => rfl
    right_inv := fun w => by funext j; cases j <;> rfl }
  refine ⟨((B ∪ B') ×ˢ Finset.univ).map e.toEmbedding,?_,?_⟩
  · have hc := discarded_fraction (C := C) hg hd (B ∪ B') (by
      rw [two_mul]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add hB hB'))
    rw [Finset.card_map, Finset.card_product, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ← Nat.card_congr e, Nat.card_prod, ← mul_assoc (2*C), mul_right_comm]
    exact Nat.mul_le_mul_right _ hc
  intro x hx
  have hx' : (fun a => x (.inl a)) ∉ B ∪ B' := by
    intro h
    apply hx
    exact Finset.mem_map.mpr ⟨e.symm x, Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩,
      e.apply_symm_apply x⟩
  obtain ⟨ha,hb⟩ := not_or.mp (mt Finset.mem_union.mpr hx')
  exact ⟨by simpa only [add_zero] using h0 x ha,hu x hb⟩

omit [NumberField K] [CharZero L] [Fintype I] [IsClosedImmersion f] in
theorem mixed_row_bounds {p d N : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (hp : ¬ p ∣ N) (i : I)
    {D T : Type} [Field D] [Algebra K D] (σ : D →ₐ[K] L)
    (label : (Fin d ⊕ T → ZMod N) →+ vectorPoints E T D)
    (Q : vectorPoints E T D) (z : vectorPoints E T L)
    (v : Fin d → L) (expA : (Fin d → L) → E.ambientPoints L)
    (V : E.total.left.Opens) {J : Type} (X : J → Γ(E.total.left,V)) (H : ℝ)
    (h0 : expA 0 = 0)
    (bound : ∀ Y : E.ambientPoints L, N • Y = 0 →
      inChart ((projectAmbient E L Y).toMul.left ≫ f) i →
      ∀ t : L, ‖t‖ ≤ 1 → rowBound E V X H (Y + expA (t • v)))
    (j : ℕ) (x u : Fin d ⊕ T → ZMod N)
    (hz : (j • z).1 = expA (((j : L) / (N : L)) • v))
    (split : receivingVector E T σ (j • Q + label x) =
      j • z + receivingVector E T σ (label (x + u)))
    (good : inChart ((projectAmbient E L (receivingPoints E σ (label x).1)).toMul.left ≫ f) i ∧
      inChart ((projectAmbient E L (receivingPoints E σ (label (x + u)).1)).toMul.left ≫ f) i) :
    rowBound E V X H (receivingVector E T σ (label x)).1 ∧
    rowBound E V X H (receivingVector E T σ (label (x + u))).1 ∧
    rowBound E V X H (receivingVector E T σ (j • Q + label x)).1 := by
  have ht (a : Fin d ⊕ T → ZMod N) : N • receivingPoints E σ (label a).1 = 0 := by
    rw [← map_nsmul]
    have h : N • (label a).1 = 0 := congrArg Prod.fst (kummer_label_torsion label a)
    rw [h,map_zero]
  have h₁ := bound _ (ht x) good.1 0 (by simp)
  have h₂ := bound _ (ht (x + u)) good.2
  have h₃ := h₂ 0 (by simp)
  rw [zero_smul,h0,add_zero] at h₁ h₃
  refine ⟨h₁,h₃,?_⟩
  rw [split]
  change rowBound E V X H ((j • z).1 + receivingPoints E σ (label (x + u)).1)
  rw [hz,add_comm]
  apply h₂
  have hu : ‖(N : L)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] L) N, norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp)
  rw [norm_div,hu,div_one]
  exact (local_norm p L).2.2.2 j

end Q484.Mixed

