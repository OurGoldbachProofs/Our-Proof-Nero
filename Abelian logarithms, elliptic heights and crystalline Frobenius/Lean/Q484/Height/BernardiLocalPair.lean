import Q484.Signed.BernardiUniformMultiple
import Q484.Height.Polar

namespace Q484.Height
open Q484.Signed Filter Topology

variable {G M K : Type*} [AddCommGroup G] [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [CompactSpace M]
    [T2Space M] [TotallyDisconnectedSpace M] [Field K] [CharZero K]

theorem bernardi_local_pair (loc : G →+ M) (b h : G → K) (hh : BernardiNormalized b h)
    (log : K → K) (mulLog : ∀ x y, x ≠ 0 → y ≠ 0 → log (x*y) = log x + log y)
    (d σ : G → K) (q : G →+ K) (b₂ : K)
    (near : ∀ᶠ A in comap loc (𝓝 0), A ≠ 0 →
      d A ≠ 0 ∧ σ A ≠ 0 ∧ b A = 2*(log (d A / σ A) - b₂*q A^2/24)) :
    ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, n ∣ m → ∀ x y : G,
      m • x ≠ 0 → m • y ≠ 0 → m • (x+y) ≠ 0 → ∀ t g : K,
      g = log (d (m • (x+y))*σ (m • x)*σ (m • y) /
        (d (m • x)*d (m • y)*σ (m • (x+y)))) + t*q (m • y) →
      (m : K)^2 * heightPolar h x y =
        g - t*q (m • y) - b₂/12*q (m • x)*q (m • y) := by
  obtain ⟨n, hn, all⟩ := bernardi_uniform_multiple loc b h hh _ near
  refine ⟨n, hn, ?_⟩
  intro m hm x y hx hy hp t g hg
  let H := fun a => 2*(log (d a / σ a) - b₂*q a^2/24)
  have hs (z : G) (hz : m • z ≠ 0) : H (m • z) = (m : K)^2 * h z :=
    ((all m hm z).2 hz).2.2.symm.trans (all m hm z).1
  obtain ⟨dx,sx,_⟩ := (all m hm x).2 hx
  obtain ⟨dy,sy,_⟩ := (all m hm y).2 hy
  obtain ⟨dp,sp,_⟩ := (all m hm (x+y)).2 hp
  rw [smul_add] at dp sp hg
  rw [← bernardi_pairing log mulLog d σ H q _ _ b₂ t g dx dy dp sx sy sp
    (map_add q _ _) (fun _ _ => rfl) hg]
  unfold heightPolar
  rw [← smul_add, hs _ hp, hs _ hx, hs _ hy]
  ring

/-- Section 8.3, within each basis. Choose denominators as functions of points,
so coincident points receive the same denominator. -/
theorem bernardi_common_pull {I : Type*} [Fintype I] {A : I → Type*}
    [∀ i, AddCommGroup (A i)] {D : Type*} [Nonempty D]
    (v : ∀ i, A i → Prop) (nt : ∀ i w, v i w → ∀ m : ℕ, 0 < m → m • w ≠ 0)
    (h : ∀ i, A i → K) (q : ∀ i, A i →+ K) (l μ : I → K) (r : I → ℕ)
    (good : ∀ i, A i → D → Prop) (val : ∀ i, A i → D → K)
    (localData : ∀ i, ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, n ∣ m → ∀ w : A i, m • w ≠ 0 →
      ∃ d, good i (m • w) d ∧ val i (m • w) d =
        (m : K)^2 * ((r i : K)*h i w + l i*μ i*(q i w)^2)) :
    ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, 0 < m → n ∣ m →
      ∃ d : ∀ i, A i → D, ∀ i w, v i w →
        good i (m • w) (d i w) ∧ val i (m • w) (d i w) / (m : K)^2 =
          (r i : K)*h i w + l i*μ i*(q i w)^2 := by
  classical
  choose n hn hv using localData
  refine ⟨∏ i, n i, Finset.prod_pos (fun i _ => hn i), ?_⟩
  intro m hm hd
  have aux (i : I) (w : A i) : ∃ d, v i w →
      good i (m • w) d ∧ val i (m • w) d / (m : K)^2 =
        (r i : K)*h i w + l i*μ i*(q i w)^2 := by
    by_cases hw : v i w
    · obtain ⟨d,hg,he⟩ := hv i m ((Finset.dvd_prod_of_mem n (Finset.mem_univ i)).trans hd)
        w (nt i w hw m hm)
      refine ⟨d, fun _ => ⟨hg, ?_⟩⟩
      rw [he, mul_div_cancel_left₀ _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm.ne'))]
    · exact ⟨Classical.arbitrary D, fun h' => (hw h').elim⟩
  choose d hgood using aux
  exact ⟨d, hgood⟩

theorem bernardi_marked_pull {I F : Type*} [Fintype I] [Field F] [Algebra F K]
    {A ι : I → Type*} [∀ i, AddCommGroup (A i)]
    (v : ∀ i, ι i → A i) (l μ : I → F) (r : I → ℕ)
    (h : ∀ i, A i → K) (q : ∀ i, A i →+ K)
    (good : ∀ i, A i → F → Prop) (val : ∀ i, A i → F → K)
    (nt : ∀ i a b w, w = v i a ∨ w = v i b ∨ w = v i a + v i b →
      ∀ m : ℕ, 0 < m → m • w ≠ 0)
    (localData : ∀ i, ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, n ∣ m → ∀ w : A i, m • w ≠ 0 →
      ∃ d, good i (m • w) d ∧ val i (m • w) d =
        (m : K)^2 * ((r i : K)*h i w + algebraMap F K (l i)*algebraMap F K (μ i)*(q i w)^2)) :
    ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, 0 < m → n ∣ m →
      ∃ d : ∀ i, A i → F, ∃ j : ∀ i, A i → K,
        (∀ i w, j i w = val i (m • w) (d i w) / (m : K)^2) ∧
        (∀ i a b w, w = v i a ∨ w = v i b ∨ w = v i a + v i b → good i (m • w) (d i w)) ∧
        (∀ i a b w, w = v i a ∨ w = v i b ∨ w = v i a + v i b →
          j i w = (r i : K)*h i w + algebraMap F K (l i)*algebraMap F K (μ i)*(q i w)^2) := by
  obtain ⟨n,hn,all⟩ := bernardi_common_pull
    (fun i w => ∃ a b, w = v i a ∨ w = v i b ∨ w = v i a + v i b)
    (by rintro i w ⟨a,b,hw⟩; exact nt i a b w hw)
    h q (fun i => algebraMap F K (l i)) (fun i => algebraMap F K (μ i)) r good val localData
  refine ⟨n,hn,?_⟩
  intro m hm hd
  obtain ⟨d, data⟩ := all m hm hd
  exact ⟨d,fun i w => val i (m • w) (d i w) / (m : K)^2,fun _ _ => rfl,
    fun i a b w hw => (data i w ⟨a,b,hw⟩).1, fun i a b w hw => (data i w ⟨a,b,hw⟩).2⟩

theorem bernardi_frame_pair (m : ℕ) (hm : 0 < m)
    (q : G →+ K) (h : G → K) (x y : G) (b₂ t g : K)
    (pair : (m : K)^2 * heightPolar h x y =
      g - t*q (m • y) - b₂/12*q (m • x)*q (m • y)) :
    heightPolar h x y = g/(m : K)^2 - t/(m : K)*q y - b₂/12*q x*q y := by
  have hn : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at pair
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  rw [pair]
  field_simp
  <;> ring

end Q484.Height


