import Q484.Signed.KummerLayerModel

namespace Q484.Signed
noncomputable section

variable (p : ℕ) {D : Type*} [Group D] (tower : ℕ → Subgroup D)
    (L : Type*) [AddCommGroup L] [DistribMulAction D L]
    [TopologicalSpace D] [TopologicalSpace L] [IsTopologicalAddGroup L]

/-- Restrict the group while keeping the coefficient group at exponent p^n. -/
def kummerLayerBaseCochain (n : ℕ) :
    kummerLayerZ p (fun _ => (⊤ : Subgroup D)) L n →+ kummerLayerZ p tower L n where
  toFun c := ⟨fun g => c.val ⟨g.val,Subgroup.mem_top _⟩,
    fun g => c.property.1 ⟨g.val,Subgroup.mem_top _⟩,
    fun g h => c.property.2.1 ⟨g.val,Subgroup.mem_top _⟩ ⟨h.val,Subgroup.mem_top _⟩,
    c.property.2.2.comp (continuous_subtype_val.subtype_mk (fun g => Subgroup.mem_top g.val))⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def kummerLayerBaseRestriction (n : ℕ) :
    kummerLayer p (fun _ => (⊤ : Subgroup D)) L n →+ kummerLayer p tower L n :=
  QuotientAddGroup.map _ _ (kummerLayerBaseCochain p tower L n) (by
    rintro c ⟨y,hy,he⟩
    exact ⟨y,hy,fun g => he ⟨g.val,Subgroup.mem_top _⟩⟩)

theorem kummerLayerBase_up (hd : Antitone tower) (n m : ℕ) (h : n ≤ m)
    (x : kummerLayer p (fun _ => (⊤ : Subgroup D)) L n) :
    kummerLayerBaseRestriction p tower L m
      (kummerLayerUp p (fun _ => (⊤ : Subgroup D)) L (fun _ _ _ => le_rfl) n m h x) =
    kummerLayerUp p tower L hd n m h (kummerLayerBaseRestriction p tower L n x) := by
  induction x using QuotientAddGroup.induction_on with
  | _ c => rfl

variable {L} [ContinuousSMul D L] {P : Type*} [AddCommGroup P] (point : P →+ L)
    (fixed : ∀ (x : P) (g : D), g • point x = point x)
    (divide : ∀ n : ℕ, ∀ x, ∃ y : L, p ^ n • y = point x)

theorem kummerLayerBase_res (n : ℕ) (x : P) :
    kummerLayerRes p tower point fixed divide n x =
      kummerLayerBaseRestriction p tower L n
        (kummerLayerRes p (fun _ => (⊤ : Subgroup D)) point fixed divide n x) := rfl

end
end Q484.Signed
