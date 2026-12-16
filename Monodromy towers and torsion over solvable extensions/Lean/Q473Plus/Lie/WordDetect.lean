import Q473Plus.Lie.JacobiCodes
import Q473Plus.Lie.LieCertificate
namespace Q473Plus.Lie.Grid.Model
open Q473Plus.Effect.Atlas
variable {r : ℕ} {σ R : Type} [CommRing R]
variable (ev : MvPolynomial σ ℤ →+* R)
    (b : Fin r → Fin r → Fin r → Formula ℤ σ) (f : Fin r → Formula ℤ σ)

def words : ℕ → List (Fin r → Formula ℤ σ)
  | 0 => List.ofFn unitCode
  | m+1 => (words m).flatMap fun x => (words m).map (prodCode b x)

def test (x : Fin r → Formula ℤ σ) : Formula ℤ σ :=
  sumCode fun i => .mul (f i) (x i)

theorem test_eval (x : Fin r → Formula ℤ σ) :
    ev (poly id (test f x)) = functional (vec ev f) (vec ev x) := by
  change ev (poly id (test f x)) = ∑ i, vec ev f i * vec ev x i
  simp only [test,ev_sum,poly,map_mul,vec]

theorem word_mem (m : ℕ) (x : Fin r → Formula ℤ σ) (hx : x ∈ words b m) :
    vec ev x ∈ layer (op ev b) ⊤ m := by
  induction m generalizing x with
  | zero => simp [layer]
  | succ m ih =>
    rw [words,List.mem_flatMap] at hx
    obtain ⟨y,hy,hx⟩ := hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    rw [ev_prod,layer]
    exact Submodule.subset_span ⟨_,ih y hy,_,ih z hz,rfl⟩

theorem word_detect (x : Fin r → Formula ℤ σ) (hx : x ∈ words b r)
    (h : ev (poly id (test f x)) ≠ 0) :
    ¬ layer (op ev b) ⊤ r ≤ LinearMap.ker (functional (vec ev f)) := by
  intro le
  rw [test_eval] at h
  exact h (le (word_mem ev b r x hx))

theorem word_induction (m : ℕ) (P : (Fin r → R) → Prop)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (a : R) x, P x → P (a • x))
    (base : ∀ x ∈ words b m, P (vec ev x))
    (x : Fin r → R) (hx : x ∈ layer (op ev b) ⊤ m) : P x := by
  induction m generalizing P x with
  | zero =>
    apply coordinates P zero add smul _ x
    intro i
    rw [← ev_unit ev]
    exact base _ (by rw [words,List.mem_ofFn]; exact ⟨i,rfl⟩)
  | succ m ih =>
    rw [layer] at hx
    induction hx using Submodule.span_induction with
    | zero => exact zero
    | add x y _ _ h k => exact add x y h k
    | smul a x _ h => exact smul a x h
    | mem x hx =>
      obtain ⟨u,hu,v,hv,rfl⟩ := hx
      refine ih (fun w => P (op ev b w v)) ?_ ?_ ?_ ?_ u hu
      · simpa using zero
      · intros; simp only [map_add,LinearMap.add_apply]; apply add <;> assumption
      · intros; simp only [map_smul,LinearMap.smul_apply]; apply smul; assumption
      intro y hy
      refine ih (fun w => P (op ev b (vec ev y) w)) ?_ ?_ ?_ ?_ v hv
      · simpa using zero
      · intros; rw [map_add]; apply add <;> assumption
      · intros; rw [map_smul]; apply smul; assumption
      intro z hz
      rw [← ev_prod]
      exact base _ (by rw [words,List.mem_flatMap]; exact ⟨y,hy,List.mem_map.mpr ⟨z,hz,rfl⟩⟩)
end Q473Plus.Lie.Grid.Model
