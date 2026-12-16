import Mathlib
open Set Filter
namespace Q473Plus.Cad
variable {G : Type} [Group G]

theorem tail_index (T : ℕ → Subgroup G) (anti : Antitone T)
    (grow : Tendsto (fun n => (T n).index) atTop atTop) (b : ℕ) :
    Tendsto (fun n => ((T (b+n)).comap (T b).subtype).index) atTop atTop := by
  apply tendsto_atTop.mpr
  intro m
  obtain ⟨i,hi⟩ := eventually_atTop.1 (grow.eventually (eventually_gt_atTop (m * (T b).index)))
  filter_upwards [eventually_ge_atTop i] with n hn
  have h : m * (T b).index < (T (b+n)).index := hi _ (hn.trans (Nat.le_add_left n b))
  rw [← Subgroup.relIndex_mul_index (anti (Nat.le_add_right b n))] at h
  exact le_of_not_gt fun hlt => h.not_ge (Nat.mul_le_mul_right _ hlt.le)

theorem tail_intersection (T : ℕ → Subgroup G) (anti : Antitone T)
    (H : Subgroup G) (eq : (⋂ i, (T i : Set G)) = (H : Set G)) (b : ℕ) :
    (⋂ n, ((T (b+n)).comap (T b).subtype : Set (T b))) = (H.comap (T b).subtype : Set (T b)) := by
  ext x
  simp only [mem_iInter,SetLike.mem_coe,Subgroup.mem_comap,Subgroup.subtype_apply]
  have he : x.val ∈ H ↔ ∀ i, x.val ∈ T i := by
    change x.val ∈ (H : Set G) ↔ _
    rw [← eq,mem_iInter]
    rfl
  rw [he]
  exact ⟨fun h i => anti (Nat.le_add_left i b) (h i),fun h n => h _⟩
end Q473Plus.Cad
