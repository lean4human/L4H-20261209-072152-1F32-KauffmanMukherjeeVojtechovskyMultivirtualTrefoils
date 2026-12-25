import Target
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Classical

/-- Shear map preserving collinearity and strict segment interiors. -/
private def mvShear (m : ℝ) (p : MVPlane) : MVPlane := (p.1, p.2 - m * p.1)

private lemma mvShear_inj (m : ℝ) : Function.Injective (mvShear m) := by
  intro p q h
  have h1 : p.1 = q.1 := by simpa [mvShear] using congrArg Prod.fst h
  have h2 : p.2 - m * p.1 = q.2 - m * q.1 := by simpa [mvShear] using congrArg Prod.snd h
  ext
  · exact h1
  · rw [h1] at h2; linarith

private lemma mvShear_interp (m : ℝ) (e : MVEdge) (t : ℝ) :
    mvInterpolate (mvShear m e.1, mvShear m e.2) t = mvShear m (mvInterpolate e t) := by
  unfold mvInterpolate mvShear
  exact Prod.ext (by ring) (by ring)

private lemma mvShear_interior (m : ℝ) (e : MVEdge) (p : MVPlane) :
    mvInterior (mvShear m e.1, mvShear m e.2) (mvShear m p) ↔ mvInterior e p := by
  unfold mvInterior
  constructor
  · rintro ⟨t, ht0, ht1, h⟩
    rw [mvShear_interp] at h
    exact ⟨t, ht0, ht1, mvShear_inj m h⟩
  · rintro ⟨t, ht0, ht1, h⟩
    exact ⟨t, ht0, ht1, by rw [mvShear_interp, h]⟩

/-- Existence of a shear slope m making all y-coordinates of a finite point set distinct. -/
private lemma exists_good_shear (S : Finset MVPlane) :
    ∃ m : ℝ, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (mvShear m p).2 ≠ (mvShear m q).2 := by
  let bad : Finset ℝ :=
    (S ×ˢ S).image (fun pq => if pq.1.1 = pq.2.1 then 0 else (pq.1.2 - pq.2.2) / (pq.1.1 - pq.2.1))
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset bad
  refine ⟨m, fun p hp q hq hpq heq => ?_⟩
  simp only [mvShear] at heq
  by_cases hx : p.1 = q.1
  · apply hpq
    ext
    · exact hx
    · rw [hx] at heq; linarith
  · apply hm
    refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
    simp only [hx, ite_false]
    have hsub : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr hx
    rw [div_eq_iff hsub]
    linarith

private noncomputable def z2 (P : Prop) : ZMod 2 := if P then 1 else 0

private lemma z2_congr {P Q : Prop} (h : P ↔ Q) : z2 P = z2 Q := by
  unfold z2; simp [h]

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private def hitsSeg (p q x : MVPlane) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (mvInterpolate (p, q) t).2 = x.2 ∧ x.1 < (mvInterpolate (p, q) t).1

private def crossesRay (v a b : MVPlane) : Prop :=
  ∃ u : ℝ, 0 < u ∧ u < 1 ∧ (mvInterpolate (a, b) u).2 = v.2 ∧ (mvInterpolate (a, b) u).1 < v.1

private def segsCross (p q a b : MVPlane) : Prop :=
  ∃ t u : ℝ, 0 < t ∧ t < 1 ∧ 0 < u ∧ u < 1 ∧ mvInterpolate (p, q) t = mvInterpolate (a, b) u

private lemma segsCross_shear (m : ℝ) (p q a b : MVPlane) :
    segsCross (mvShear m p) (mvShear m q) (mvShear m a) (mvShear m b) ↔ segsCross p q a b := by
  unfold segsCross
  constructor <;> rintro ⟨t, u, ht0, ht1, hu0, hu1, h⟩
  · rw [mvShear_interp m (p, q) t, mvShear_interp m (a, b) u] at h
    exact ⟨t, u, ht0, ht1, hu0, hu1, mvShear_inj m h⟩
  · exact ⟨t, u, ht0, ht1, hu0, hu1, by rw [mvShear_interp m (p, q) t, mvShear_interp m (a, b) u, h]⟩

private lemma mvInterpolate_symm (p q : MVPlane) (t : ℝ) :
    mvInterpolate (q, p) (1 - t) = mvInterpolate (p, q) t := by
  unfold mvInterpolate
  exact Prod.ext (by ring) (by ring)

private lemma hitsSeg_symm (p q x : MVPlane) : hitsSeg q p x ↔ hitsSeg p q x := by
  constructor <;> rintro ⟨t, ht0, ht1, hy, hx⟩
  · exact ⟨1 - t, by linarith, by linarith, by rwa [mvInterpolate_symm], by rwa [mvInterpolate_symm]⟩
  · exact ⟨1 - t, by linarith, by linarith, by rwa [mvInterpolate_symm], by rwa [mvInterpolate_symm]⟩

private lemma crossesRay_symm (v a b : MVPlane) : crossesRay v b a ↔ crossesRay v a b := by
  constructor <;> rintro ⟨u, hu0, hu1, hy, hx⟩
  · exact ⟨1 - u, by linarith, by linarith, by rwa [mvInterpolate_symm], by rwa [mvInterpolate_symm]⟩
  · exact ⟨1 - u, by linarith, by linarith, by rwa [mvInterpolate_symm], by rwa [mvInterpolate_symm]⟩

private lemma segsCross_symm_left (p q a b : MVPlane) : segsCross q p a b ↔ segsCross p q a b := by
  constructor <;> rintro ⟨t, u, ht0, ht1, hu0, hu1, h⟩
  · exact ⟨1 - t, u, by linarith, by linarith, hu0, hu1, by rwa [mvInterpolate_symm]⟩
  · exact ⟨1 - t, u, by linarith, by linarith, hu0, hu1, by rwa [mvInterpolate_symm]⟩

private lemma segsCross_symm_right (p q a b : MVPlane) : segsCross p q b a ↔ segsCross p q a b := by
  constructor <;> rintro ⟨t, u, ht0, ht1, hu0, hu1, h⟩
  · exact ⟨t, 1 - u, ht0, ht1, by linarith, by linarith, by rwa [mvInterpolate_symm]⟩
  · exact ⟨t, 1 - u, ht0, ht1, by linarith, by linarith, by rwa [mvInterpolate_symm]⟩

private noncomputable def xAtY (p q : MVPlane) (y : ℝ) : ℝ :=
  p.1 + (y - p.2) / (q.2 - p.2) * (q.1 - p.1)

private lemma xAtY_eq_interp (p q : MVPlane) (hpq : p.2 ≠ q.2) (t : ℝ) :
    xAtY p q (mvInterpolate (p, q) t).2 = (mvInterpolate (p, q) t).1 := by
  unfold xAtY mvInterpolate
  dsimp
  have hne : q.2 - p.2 ≠ 0 := sub_ne_zero.mpr hpq.symm
  field_simp [hne]
  ring

private lemma hitsSeg_iff_of_lt (p q x : MVPlane) (hpq : p.2 < q.2) :
    hitsSeg p q x ↔ p.2 < x.2 ∧ x.2 < q.2 ∧ x.1 < xAtY p q x.2 := by
  have hne : q.2 - p.2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpq)
  have hpos : 0 < q.2 - p.2 := sub_pos.mpr hpq
  constructor
  · rintro ⟨t, ht0, ht1, hy, hx⟩
    have hy' : (1 - t) * p.2 + t * q.2 = x.2 := hy
    have h1 : p.2 < x.2 := by nlinarith
    have h2 : x.2 < q.2 := by nlinarith
    have h3 : x.1 < xAtY p q x.2 := by
      rw [← hy, xAtY_eq_interp p q (ne_of_lt hpq) t]
      exact hx
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(x.2 - p.2) / (q.2 - p.2), div_pos (sub_pos.mpr h1) hpos,
      (div_lt_one hpos).mpr (by linarith), ?_, ?_⟩
    · unfold mvInterpolate; dsimp; field_simp [hne]; ring
    · unfold mvInterpolate; unfold xAtY at h3; dsimp; field_simp [hne] at h3 ⊢; linarith

private lemma crossesRay_iff_of_lt (v a b : MVPlane) (hab : a.2 < b.2) :
    crossesRay v a b ↔ a.2 < v.2 ∧ v.2 < b.2 ∧ xAtY a b v.2 < v.1 := by
  have hne : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
  have hpos : 0 < b.2 - a.2 := sub_pos.mpr hab
  constructor
  · rintro ⟨u, hu0, hu1, hy, hx⟩
    have hy' : (1 - u) * a.2 + u * b.2 = v.2 := hy
    have h1 : a.2 < v.2 := by nlinarith
    have h2 : v.2 < b.2 := by nlinarith
    have h3 : xAtY a b v.2 < v.1 := by
      rw [← hy, xAtY_eq_interp a b (ne_of_lt hab) u]
      exact hx
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(v.2 - a.2) / (b.2 - a.2), div_pos (sub_pos.mpr h1) hpos,
      (div_lt_one hpos).mpr (by linarith), ?_, ?_⟩
    · unfold mvInterpolate; dsimp; field_simp [hne]; ring
    · unfold mvInterpolate; unfold xAtY at h3; dsimp; field_simp [hne] at h3 ⊢; linarith

private lemma segsCross_iff_of_lt (p q a b : MVPlane) (hpq : p.2 < q.2) (hab : a.2 < b.2) :
    segsCross p q a b ↔
      ∃ y : ℝ, max p.2 a.2 < y ∧ y < min q.2 b.2 ∧ xAtY p q y = xAtY a b y := by
  have hpq' : 0 < q.2 - p.2 := sub_pos.mpr hpq
  have hab' : 0 < b.2 - a.2 := sub_pos.mpr hab
  constructor
  · rintro ⟨t, u, ht0, ht1, hu0, hu1, h⟩
    refine ⟨(mvInterpolate (p, q) t).2, ?_, ?_, ?_⟩
    · have hy : (mvInterpolate (p, q) t).2 = (mvInterpolate (a, b) u).2 := congrArg Prod.snd h
      have h1 : p.2 < (mvInterpolate (p, q) t).2 := by unfold mvInterpolate; dsimp; nlinarith
      have h2 : a.2 < (mvInterpolate (a, b) u).2 := by unfold mvInterpolate; dsimp; nlinarith
      exact max_lt h1 (by linarith)
    · have hy : (mvInterpolate (p, q) t).2 = (mvInterpolate (a, b) u).2 := congrArg Prod.snd h
      have h1 : (mvInterpolate (p, q) t).2 < q.2 := by unfold mvInterpolate; dsimp; nlinarith
      have h2 : (mvInterpolate (a, b) u).2 < b.2 := by unfold mvInterpolate; dsimp; nlinarith
      exact lt_min h1 (by linarith)
    · have h1 := xAtY_eq_interp p q (ne_of_lt hpq) t
      have h2 := xAtY_eq_interp a b (ne_of_lt hab) u
      rw [h1, h, ← h2]
  · rintro ⟨y, hyL, hyR, hxeq⟩
    have hp1 : p.2 < y := lt_of_le_of_lt (le_max_left _ _) hyL
    have ha1 : a.2 < y := lt_of_le_of_lt (le_max_right _ _) hyL
    have hq1 : y < q.2 := lt_of_lt_of_le hyR (min_le_left _ _)
    have hb1 : y < b.2 := lt_of_lt_of_le hyR (min_le_right _ _)
    refine ⟨(y - p.2) / (q.2 - p.2), (y - a.2) / (b.2 - a.2),
      div_pos (sub_pos.mpr hp1) hpq', (div_lt_one hpq').mpr (by linarith),
      div_pos (sub_pos.mpr ha1) hab', (div_lt_one hab').mpr (by linarith), ?_⟩
    have hne1 : q.2 - p.2 ≠ 0 := ne_of_gt hpq'
    have hne2 : b.2 - a.2 ≠ 0 := ne_of_gt hab'
    ext
    · unfold mvInterpolate; unfold xAtY at hxeq; dsimp; field_simp [hne1, hne2] at hxeq ⊢; linarith
    · unfold mvInterpolate; dsimp; field_simp [hne1, hne2]; ring

/-- Affine root criterion on an open interval (yL, yR). -/
private lemma affine_root_iff {c d yL yR : ℝ} (hLR : yL < yR)
    (hL : c * yL + d ≠ 0) (hR : c * yR + d ≠ 0) :
    (∃ y : ℝ, yL < y ∧ y < yR ∧ c * y + d = 0) ↔
      ((0 < c * yL + d) ↔ ¬ (0 < c * yR + d)) := by
  constructor
  · rintro ⟨y, hyL, hyR, hy⟩
    have hc : c ≠ 0 := by
      intro hc0; subst hc0; simp at hy hL; exact hL hy
    have h1 : c * yL + d = c * (yL - y) := by linarith
    have h2 : c * yR + d = c * (yR - y) := by linarith
    rw [h1, h2]
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · constructor <;> intro _ <;> nlinarith
    · constructor <;> intro _ <;> nlinarith
  · intro hiff
    have hprod : (c * yL + d) * (c * yR + d) < 0 := by
      rcases lt_or_gt_of_ne hL with hLn | hLp
      · have hRp : 0 < c * yR + d := by
          by_contra hRn
          exact (not_lt.mpr (le_of_lt hLn)) (hiff.mpr hRn)
        nlinarith
      · have hRn : c * yR + d < 0 := lt_of_le_of_ne (not_lt.mp (hiff.mp hLp)) hR
        nlinarith
    have hc : c ≠ 0 := by
      intro hc0; subst hc0; simp at hprod; nlinarith
    refine ⟨-d / c, ?_, ?_, ?_⟩
    · have heqL : c * (yL - (-d / c)) = c * yL + d := by field_simp [hc]; ring
      have heqR : c * (yR - (-d / c)) = c * yR + d := by field_simp [hc]; ring
      rcases lt_or_gt_of_ne hc with hneg | hpos
      · have hLp : 0 < c * yL + d := by
          by_contra hLn
          have hLn' : c * yL + d < 0 := lt_of_le_of_ne (not_lt.mp hLn) hL
          have hRp : 0 < c * yR + d := by nlinarith
          nlinarith
        nlinarith
      · have hLn : c * yL + d < 0 := by
          by_contra hLp
          have hLp' : 0 < c * yL + d := lt_of_le_of_ne (not_lt.mp hLp) (Ne.symm hL)
          have hRn : c * yR + d < 0 := by nlinarith
          nlinarith
        nlinarith
    · have heqL : c * (yL - (-d / c)) = c * yL + d := by field_simp [hc]; ring
      have heqR : c * (yR - (-d / c)) = c * yR + d := by field_simp [hc]; ring
      rcases lt_or_gt_of_ne hc with hneg | hpos
      · have hRn : c * yR + d < 0 := by
          by_contra hRp
          have hRp' : 0 < c * yR + d := lt_of_le_of_ne (not_lt.mp hRp) (Ne.symm hR)
          have hLn : c * yL + d < 0 := by nlinarith
          nlinarith
        nlinarith
      · have hRp : 0 < c * yR + d := by
          by_contra hRn
          have hRn' : c * yR + d < 0 := lt_of_le_of_ne (not_lt.mp hRn) hR
          have hLp : 0 < c * yL + d := by nlinarith
          nlinarith
        nlinarith
    · field_simp [hc]; ring

/-- Elementary 2D ray-casting parity identity for two non-degenerate segments in sheared coords. -/
private lemma seg_ray_parity_lt (p q a b : MVPlane)
    (hpq : p.2 < q.2) (hab : a.2 < b.2)
    (hap : a.2 ≠ p.2) (_haq : a.2 ≠ q.2) (_hbp : b.2 ≠ p.2) (hbq : b.2 ≠ q.2)
    (ha_not : ¬ mvInterior (p, q) a) (hb_not : ¬ mvInterior (p, q) b)
    (hp_not : ¬ mvInterior (a, b) p) (hq_not : ¬ mvInterior (a, b) q) :
    z2 (hitsSeg p q a) + z2 (hitsSeg p q b) =
      z2 (segsCross p q a b) + z2 (crossesRay p a b) + z2 (crossesRay q a b) := by
  rw [z2_congr (hitsSeg_iff_of_lt p q a hpq), z2_congr (hitsSeg_iff_of_lt p q b hpq),
      z2_congr (crossesRay_iff_of_lt p a b hab), z2_congr (crossesRay_iff_of_lt q a b hab),
      z2_congr (segsCross_iff_of_lt p q a b hpq hab)]
  by_cases hI : max p.2 a.2 < min q.2 b.2
  · let c : ℝ := (q.1 - p.1) / (q.2 - p.2) - (b.1 - a.1) / (b.2 - a.2)
    let d : ℝ := (p.1 - p.2 * (q.1 - p.1) / (q.2 - p.2)) - (a.1 - a.2 * (b.1 - a.1) / (b.2 - a.2))
    have hcd : ∀ y, xAtY p q y - xAtY a b y = c * y + d := by
      intro y; unfold xAtY; dsimp [c, d]; ring
    have hL_ne : c * max p.2 a.2 + d ≠ 0 := by
      rw [← hcd]
      rcases lt_or_gt_of_ne hap with hap' | hpa
      · rw [max_eq_left (le_of_lt hap')]
        have hp_b : p.2 < b.2 := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hI (min_le_right _ _))
        intro h0
        apply hp_not
        have hxp : xAtY p q p.2 = p.1 := by unfold xAtY; ring
        have hx : xAtY a b p.2 = p.1 := by linarith
        have hpos : 0 < b.2 - a.2 := sub_pos.mpr hab
        have hne : b.2 - a.2 ≠ 0 := ne_of_gt hpos
        refine ⟨(p.2 - a.2) / (b.2 - a.2), div_pos (sub_pos.mpr hap') hpos,
          (div_lt_one hpos).mpr (by linarith), ?_⟩
        ext
        · unfold mvInterpolate; unfold xAtY at hx; dsimp; field_simp [hne] at hx ⊢; linarith
        · unfold mvInterpolate; dsimp; field_simp [hne]; ring
      · rw [max_eq_right (le_of_lt hpa)]
        have ha_q : a.2 < q.2 := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hI (min_le_left _ _))
        intro h0
        apply ha_not
        have hxa : xAtY a b a.2 = a.1 := by unfold xAtY; ring
        have hx : xAtY p q a.2 = a.1 := by linarith
        have hpos : 0 < q.2 - p.2 := sub_pos.mpr hpq
        have hne : q.2 - p.2 ≠ 0 := ne_of_gt hpos
        refine ⟨(a.2 - p.2) / (q.2 - p.2), div_pos (sub_pos.mpr hpa) hpos,
          (div_lt_one hpos).mpr (by linarith), ?_⟩
        ext
        · unfold mvInterpolate; unfold xAtY at hx; dsimp; field_simp [hne] at hx ⊢; linarith
        · unfold mvInterpolate; dsimp; field_simp [hne]; ring
    have hR_ne : c * min q.2 b.2 + d ≠ 0 := by
      rw [← hcd]
      rcases lt_or_gt_of_ne hbq with hbq' | hqb
      · rw [min_eq_right (le_of_lt hbq')]
        have hb_p : p.2 < b.2 := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hI (min_le_right _ _))
        intro h0
        apply hb_not
        have hxb : xAtY a b b.2 = b.1 := by
          unfold xAtY; have hne : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab); field_simp [hne]; ring
        have hx : xAtY p q b.2 = b.1 := by linarith
        have hpos : 0 < q.2 - p.2 := sub_pos.mpr hpq
        have hne : q.2 - p.2 ≠ 0 := ne_of_gt hpos
        refine ⟨(b.2 - p.2) / (q.2 - p.2), div_pos (sub_pos.mpr hb_p) hpos,
          (div_lt_one hpos).mpr (by linarith), ?_⟩
        ext
        · unfold mvInterpolate; unfold xAtY at hx; dsimp; field_simp [hne] at hx ⊢; linarith
        · unfold mvInterpolate; dsimp; field_simp [hne]; ring
      · rw [min_eq_left (le_of_lt hqb)]
        have hq_a : a.2 < q.2 := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hI (min_le_left _ _))
        intro h0
        apply hq_not
        have hxq : xAtY p q q.2 = q.1 := by
          unfold xAtY; have hne : q.2 - p.2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpq); field_simp [hne]; ring
        have hx : xAtY a b q.2 = q.1 := by linarith
        have hpos : 0 < b.2 - a.2 := sub_pos.mpr hab
        have hne : b.2 - a.2 ≠ 0 := ne_of_gt hpos
        refine ⟨(q.2 - a.2) / (b.2 - a.2), div_pos (sub_pos.mpr hq_a) hpos,
          (div_lt_one hpos).mpr (by linarith), ?_⟩
        ext
        · unfold mvInterpolate; unfold xAtY at hx; dsimp; field_simp [hne] at hx ⊢; linarith
        · unfold mvInterpolate; dsimp; field_simp [hne]; ring
    have hcross : (∃ y, max p.2 a.2 < y ∧ y < min q.2 b.2 ∧ xAtY p q y = xAtY a b y) ↔
        ((0 < c * max p.2 a.2 + d) ↔ ¬ (0 < c * min q.2 b.2 + d)) := by
      have : (∃ y, max p.2 a.2 < y ∧ y < min q.2 b.2 ∧ xAtY p q y = xAtY a b y) ↔
          (∃ y, max p.2 a.2 < y ∧ y < min q.2 b.2 ∧ c * y + d = 0) := by
        constructor <;> rintro ⟨y, h1, h2, h3⟩ <;> refine ⟨y, h1, h2, ?_⟩
        · rw [← hcd]; linarith
        · have := hcd y; linarith
      rw [this, affine_root_iff hI hL_ne hR_ne]
    have hL_eq : z2 (p.2 < a.2 ∧ a.2 < q.2 ∧ a.1 < xAtY p q a.2) +
        z2 (a.2 < p.2 ∧ p.2 < b.2 ∧ xAtY a b p.2 < p.1) =
        z2 (0 < c * max p.2 a.2 + d) := by
      rw [← hcd]
      rcases lt_or_gt_of_ne hap with hap' | hpa
      · have hp_b : p.2 < b.2 := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hI (min_le_right _ _))
        have hxp : xAtY p q p.2 = p.1 := by unfold xAtY; ring
        rw [max_eq_left (le_of_lt hap'), hxp]
        have hfalse : ¬ (p.2 < a.2 ∧ a.2 < q.2 ∧ a.1 < xAtY p q a.2) := fun h => by linarith
        unfold z2
        simp only [hfalse, ite_false, zero_add, hap', hp_b, true_and, sub_pos]
      · have ha_q : a.2 < q.2 := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hI (min_le_left _ _))
        have hxa : xAtY a b a.2 = a.1 := by unfold xAtY; ring
        rw [max_eq_right (le_of_lt hpa), hxa]
        have hfalse : ¬ (a.2 < p.2 ∧ p.2 < b.2 ∧ xAtY a b p.2 < p.1) := fun h => by linarith
        unfold z2
        simp only [hfalse, ite_false, add_zero, hpa, ha_q, true_and, sub_pos]
    have hR_eq : z2 (p.2 < b.2 ∧ b.2 < q.2 ∧ b.1 < xAtY p q b.2) +
        z2 (a.2 < q.2 ∧ q.2 < b.2 ∧ xAtY a b q.2 < q.1) =
        z2 (0 < c * min q.2 b.2 + d) := by
      rw [← hcd]
      rcases lt_or_gt_of_ne hbq with hbq' | hqb
      · have hb_p : p.2 < b.2 := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hI (min_le_right _ _))
        have hxb : xAtY a b b.2 = b.1 := by
          unfold xAtY; have hne : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab); field_simp [hne]; ring
        rw [min_eq_right (le_of_lt hbq'), hxb]
        have hfalse : ¬ (a.2 < q.2 ∧ q.2 < b.2 ∧ xAtY a b q.2 < q.1) := fun h => by linarith
        unfold z2
        simp only [hfalse, ite_false, add_zero, hb_p, hbq', true_and, sub_pos]
      · have hq_a : a.2 < q.2 := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hI (min_le_left _ _))
        have hxq : xAtY p q q.2 = q.1 := by
          unfold xAtY; have hne : q.2 - p.2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpq); field_simp [hne]; ring
        rw [min_eq_left (le_of_lt hqb), hxq]
        have hfalse : ¬ (p.2 < b.2 ∧ b.2 < q.2 ∧ b.1 < xAtY p q b.2) := fun h => by linarith
        unfold z2
        simp only [hfalse, ite_false, zero_add, hq_a, hqb, true_and, sub_pos]
    have hxor : z2 (0 < c * max p.2 a.2 + d) + z2 (0 < c * min q.2 b.2 + d) =
        z2 ((0 < c * max p.2 a.2 + d) ↔ ¬ (0 < c * min q.2 b.2 + d)) := by
      unfold z2
      by_cases h1 : 0 < c * max p.2 a.2 + d <;> by_cases h2 : 0 < c * min q.2 b.2 + d
      · simp [h1, h2]; decide
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [z2_congr hcross, ← hxor, ← hL_eq, ← hR_eq]
    have h2p : ∀ x : ZMod 2, x + x = 0 := by intro x; fin_cases x <;> decide
    calc
      z2 (p.2 < a.2 ∧ a.2 < q.2 ∧ a.1 < xAtY p q a.2) +
        z2 (p.2 < b.2 ∧ b.2 < q.2 ∧ b.1 < xAtY p q b.2)
          = z2 (p.2 < a.2 ∧ a.2 < q.2 ∧ a.1 < xAtY p q a.2) +
            z2 (p.2 < b.2 ∧ b.2 < q.2 ∧ b.1 < xAtY p q b.2) +
            (z2 (a.2 < p.2 ∧ p.2 < b.2 ∧ xAtY a b p.2 < p.1) +
             z2 (a.2 < p.2 ∧ p.2 < b.2 ∧ xAtY a b p.2 < p.1)) +
            (z2 (a.2 < q.2 ∧ q.2 < b.2 ∧ xAtY a b q.2 < q.1) +
             z2 (a.2 < q.2 ∧ q.2 < b.2 ∧ xAtY a b q.2 < q.1)) := by
              rw [h2p, h2p, add_zero, add_zero]
      _ = z2 (p.2 < a.2 ∧ a.2 < q.2 ∧ a.1 < xAtY p q a.2) +
            z2 (a.2 < p.2 ∧ p.2 < b.2 ∧ xAtY a b p.2 < p.1) +
            (z2 (p.2 < b.2 ∧ b.2 < q.2 ∧ b.1 < xAtY p q b.2) +
             z2 (a.2 < q.2 ∧ q.2 < b.2 ∧ xAtY a b q.2 < q.1)) +
            z2 (a.2 < p.2 ∧ p.2 < b.2 ∧ xAtY a b p.2 < p.1) +
            z2 (a.2 < q.2 ∧ q.2 < b.2 ∧ xAtY a b q.2 < q.1) := by ring
  · have hle : min q.2 b.2 ≤ max p.2 a.2 := not_lt.mp hI
    have hdisj : q.2 ≤ a.2 ∨ b.2 ≤ p.2 := by
      rcases le_total q.2 b.2 with hqb | hbq' <;> rcases le_total p.2 a.2 with hpa | hap'
      · rw [min_eq_left hqb, max_eq_right hpa] at hle; exact Or.inl hle
      · rw [min_eq_left hqb, max_eq_left hap'] at hle; linarith
      · rw [min_eq_right hbq', max_eq_right hpa] at hle; linarith
      · rw [min_eq_right hbq', max_eq_left hap'] at hle; exact Or.inr hle
    have h1 : ¬ (p.2 < a.2 ∧ a.2 < q.2 ∧ a.1 < xAtY p q a.2) := fun h => by rcases hdisj with _ | _ <;> linarith
    have h2 : ¬ (p.2 < b.2 ∧ b.2 < q.2 ∧ b.1 < xAtY p q b.2) := fun h => by rcases hdisj with _ | _ <;> linarith
    have h3 : ¬ (a.2 < p.2 ∧ p.2 < b.2 ∧ xAtY a b p.2 < p.1) := fun h => by rcases hdisj with _ | _ <;> linarith
    have h4 : ¬ (a.2 < q.2 ∧ q.2 < b.2 ∧ xAtY a b q.2 < q.1) := fun h => by rcases hdisj with _ | _ <;> linarith
    have h5 : ¬ (∃ y, max p.2 a.2 < y ∧ y < min q.2 b.2 ∧ xAtY p q y = xAtY a b y) := by
      rintro ⟨y, hy1, hy2, _⟩; linarith
    rw [z2_congr (iff_false_intro h1), z2_congr (iff_false_intro h2),
        z2_congr (iff_false_intro h3), z2_congr (iff_false_intro h4),
        z2_congr (iff_false_intro h5)]
    unfold z2; simp

private lemma seg_ray_parity (p q a b : MVPlane)
    (hpq : p.2 ≠ q.2) (hab : a.2 ≠ b.2)
    (hap : a.2 ≠ p.2) (haq : a.2 ≠ q.2) (hbp : b.2 ≠ p.2) (hbq : b.2 ≠ q.2)
    (ha_not : ¬ mvInterior (p, q) a) (hb_not : ¬ mvInterior (p, q) b)
    (hp_not : ¬ mvInterior (a, b) p) (hq_not : ¬ mvInterior (a, b) q) :
    z2 (hitsSeg p q a) + z2 (hitsSeg p q b) =
      z2 (segsCross p q a b) + z2 (crossesRay p a b) + z2 (crossesRay q a b) := by
  have hint_symm : ∀ u v x, mvInterior (v, u) x ↔ mvInterior (u, v) x := by
    intro u v x
    constructor <;> rintro ⟨t, ht0, ht1, h⟩ <;>
      exact ⟨1 - t, by linarith, by linarith, by rwa [mvInterpolate_symm]⟩
  rcases lt_or_gt_of_ne hpq with hpq1 | hpq2 <;> rcases lt_or_gt_of_ne hab with hab1 | hab2
  · exact seg_ray_parity_lt p q a b hpq1 hab1 hap haq hbp hbq ha_not hb_not hp_not hq_not
  · have h := seg_ray_parity_lt p q b a hpq1 hab2 hbp hbq hap haq hb_not ha_not
      (by rwa [hint_symm]) (by rwa [hint_symm])
    rw [z2_congr (crossesRay_symm p a b), z2_congr (crossesRay_symm q a b),
        z2_congr (segsCross_symm_right p q a b)] at h
    rw [add_comm (z2 (hitsSeg p q a))]
    exact h
  · have h := seg_ray_parity_lt q p a b hpq2 hab1 haq hap hbq hbp
      (by rwa [hint_symm]) (by rwa [hint_symm]) hq_not hp_not
    rw [z2_congr (hitsSeg_symm p q a), z2_congr (hitsSeg_symm p q b),
        z2_congr (segsCross_symm_left p q a b)] at h
    rw [h]; ring
  · have h := seg_ray_parity_lt q p b a hpq2 hab2 hbq hbp haq hap
      (by rwa [hint_symm]) (by rwa [hint_symm]) (by rwa [hint_symm]) (by rwa [hint_symm])
    rw [z2_congr (hitsSeg_symm p q a), z2_congr (hitsSeg_symm p q b),
        z2_congr (crossesRay_symm p a b), z2_congr (crossesRay_symm q a b),
        z2_congr (segsCross_symm_right q p a b), z2_congr (segsCross_symm_left p q a b)] at h
    rw [add_comm (z2 (hitsSeg p q a)), h]; ring

/-- Closed-polygon vs open-path mod-2 intersection parity depends only on the path endpoints. -/
private lemma list_sum_z2_telescope (f : MVPlane → ZMod 2) :
    ∀ (vs : List MVPlane), 2 ≤ vs.length →
      ((mvPathEdges vs).map (fun e => f e.1 + f e.2)).sum =
        f (vs.head!) + f (vs.getLast!)
  | [], h => by simp at h
  | [_], h => by simp at h
  | [u, v], _ => by simp [mvPathEdges]
  | u :: v :: w :: rest, _ => by
    have ih := list_sum_z2_telescope f (v :: w :: rest) (by simp)
    have hpe : mvPathEdges (u :: v :: w :: rest) = (u, v) :: mvPathEdges (v :: w :: rest) := rfl
    rw [hpe, List.map_cons, List.sum_cons, ih]
    have hgl : (u :: v :: w :: rest).getLast! = (v :: w :: rest).getLast! := by
      simp [List.getLast!]
    rw [List.head!_cons, hgl]
    have h2 : f v + f v = 0 := zmod2_add_self (f v)
    calc
      f u + f v + (f v + f ((w :: rest).getLast!))
          = f u + (f v + f v) + f ((w :: rest).getLast!) := by ring
      _ = f u + f ((w :: rest).getLast!) := by rw [h2, add_zero]

private lemma list_sum_z2_closed (f : MVPlane → ZMod 2) (vs : List MVPlane) (h : 1 ≤ vs.length) :
    ((mvClosedEdges vs).map (fun e => f e.1 + f e.2)).sum = 0 := by
  cases vs with
  | nil => simp at h
  | cons v rest =>
    have hlen : 2 ≤ (v :: rest ++ (v :: rest).take 1).length := by simp
    have ht := list_sum_z2_telescope f (v :: rest ++ (v :: rest).take 1) hlen
    unfold mvClosedEdges
    rw [ht]
    simp only [List.take_succ_cons, List.take_zero, List.cons_append, List.head!_cons]
    have hlast : (v :: (rest ++ [v])).getLast! = v := by
      have : (v :: (rest ++ [v])).getLast? = some v := by
        rw [List.getLast?_eq_some_getLast (by simp)]
        simp
      simpa [List.getLast!_eq_getLast?_getD] using congrArg (fun o => o.getD default) this
    rw [hlast]
    exact zmod2_add_self (f v)

/-- Two paths with the same endpoints have the same mod-2 intersection count with a closed polygon. -/
private lemma polygon_two_paths_parity (poly arc1 arc2 : List MVPlane)
    (hpoly : 2 ≤ poly.length) (harc1 : 2 ≤ arc1.length) (harc2 : 2 ≤ arc2.length)
    (hhead : arc1.head! = arc2.head!) (hlast : arc1.getLast! = arc2.getLast!)
    (hdisj1 : ∀ p ∈ poly, ∀ a ∈ arc1, p ≠ a)
    (hdisj2 : ∀ p ∈ poly, ∀ a ∈ arc2, p ≠ a)
    (hno_int1 : ∀ e ∈ mvClosedEdges poly, ∀ a ∈ arc1, ¬ mvInterior e a)
    (hno_int2 : ∀ e ∈ mvClosedEdges poly, ∀ a ∈ arc2, ¬ mvInterior e a)
    (hno_int1' : ∀ f ∈ mvPathEdges arc1, ∀ p ∈ poly, ¬ mvInterior f p)
    (hno_int2' : ∀ f ∈ mvPathEdges arc2, ∀ p ∈ poly, ¬ mvInterior f p)
    (hpoly_ne : ∀ e ∈ mvClosedEdges poly, e.1 ≠ e.2)
    (harc1_ne : ∀ f ∈ mvPathEdges arc1, f.1 ≠ f.2)
    (harc2_ne : ∀ f ∈ mvPathEdges arc2, f.1 ≠ f.2) :
    ((mvClosedEdges poly).map fun e => ((mvPathEdges arc1).map fun f => z2 (segsCross e.1 e.2 f.1 f.2)).sum).sum =
    ((mvClosedEdges poly).map fun e => ((mvPathEdges arc2).map fun f => z2 (segsCross e.1 e.2 f.1 f.2)).sum).sum := by
  let S : Finset MVPlane := (poly ++ arc1 ++ arc2).toFinset
  obtain ⟨m, hm⟩ := exists_good_shear S
  have hS_poly : ∀ p ∈ poly, p ∈ S := fun p hp => List.mem_toFinset.mpr (by simp [hp])
  have hS_arc1 : ∀ a ∈ arc1, a ∈ S := fun a ha => List.mem_toFinset.mpr (by simp [ha])
  have hS_arc2 : ∀ a ∈ arc2, a ∈ S := fun a ha => List.mem_toFinset.mpr (by simp [ha])
  have hpoly_ends : ∀ e ∈ mvClosedEdges poly, e.1 ∈ poly ∧ e.2 ∈ poly := by
    intro e he
    have hmem := List.of_mem_zip he
    constructor
    · have := hmem.1; simp only [List.mem_append] at this
      rcases this with h | h
      · exact h
      · exact List.mem_of_mem_take h
    · have := List.mem_of_mem_tail hmem.2; simp only [List.mem_append] at this
      rcases this with h | h
      · exact h
      · exact List.mem_of_mem_take h
  have hpath_ends : ∀ (arc : List MVPlane), ∀ f ∈ mvPathEdges arc, f.1 ∈ arc ∧ f.2 ∈ arc := by
    intro arc f hf
    have hmem := List.of_mem_zip hf
    exact ⟨hmem.1, List.mem_of_mem_tail hmem.2⟩
  let rayP : MVPlane → ZMod 2 := fun x =>
    ((mvClosedEdges poly).map fun e => z2 (hitsSeg (mvShear m e.1) (mvShear m e.2) (mvShear m x))).sum
  have h_arc : ∀ (arc : List MVPlane) (harc : 2 ≤ arc.length)
      (hS_arc : ∀ a ∈ arc, a ∈ S)
      (hdisj : ∀ p ∈ poly, ∀ a ∈ arc, p ≠ a)
      (hno_int : ∀ e ∈ mvClosedEdges poly, ∀ a ∈ arc, ¬ mvInterior e a)
      (hno_int' : ∀ f ∈ mvPathEdges arc, ∀ p ∈ poly, ¬ mvInterior f p)
      (harc_ne : ∀ f ∈ mvPathEdges arc, f.1 ≠ f.2),
      ((mvClosedEdges poly).map fun e => ((mvPathEdges arc).map fun f => z2 (segsCross e.1 e.2 f.1 f.2)).sum).sum =
        rayP (arc.head!) + rayP (arc.getLast!) := by
    intro arc harc hS_arc hdisj hno_int hno_int' harc_ne
    have hstep : ∀ f ∈ mvPathEdges arc,
        ((mvClosedEdges poly).map fun e => z2 (segsCross e.1 e.2 f.1 f.2)).sum =
          rayP f.1 + rayP f.2 := by
      intro f hf
      have ⟨hf1, hf2⟩ := hpath_ends arc f hf
      have h_each : ∀ e ∈ mvClosedEdges poly,
          z2 (hitsSeg (mvShear m e.1) (mvShear m e.2) (mvShear m f.1)) +
          z2 (hitsSeg (mvShear m e.1) (mvShear m e.2) (mvShear m f.2)) =
          z2 (segsCross e.1 e.2 f.1 f.2) +
          (z2 (crossesRay (mvShear m e.1) (mvShear m f.1) (mvShear m f.2)) +
           z2 (crossesRay (mvShear m e.2) (mvShear m f.1) (mvShear m f.2))) := by
        intro e he
        have ⟨he1, he2⟩ := hpoly_ends e he
        rw [← z2_congr (segsCross_shear m e.1 e.2 f.1 f.2), ← add_assoc]
        exact seg_ray_parity (mvShear m e.1) (mvShear m e.2) (mvShear m f.1) (mvShear m f.2)
          (hm e.1 (hS_poly _ he1) e.2 (hS_poly _ he2) (hpoly_ne e he))
          (hm f.1 (hS_arc _ hf1) f.2 (hS_arc _ hf2) (harc_ne f hf))
          (hm f.1 (hS_arc _ hf1) e.1 (hS_poly _ he1) (Ne.symm (hdisj _ he1 _ hf1)))
          (hm f.1 (hS_arc _ hf1) e.2 (hS_poly _ he2) (Ne.symm (hdisj _ he2 _ hf1)))
          (hm f.2 (hS_arc _ hf2) e.1 (hS_poly _ he1) (Ne.symm (hdisj _ he1 _ hf2)))
          (hm f.2 (hS_arc _ hf2) e.2 (hS_poly _ he2) (Ne.symm (hdisj _ he2 _ hf2)))
          (by rw [mvShear_interior]; exact hno_int e he f.1 hf1)
          (by rw [mvShear_interior]; exact hno_int e he f.2 hf2)
          (by rw [mvShear_interior]; exact hno_int' f hf e.1 he1)
          (by rw [mvShear_interior]; exact hno_int' f hf e.2 he2)
      have hsum_add : ∀ (l : List MVEdge) (g₁ g₂ : MVEdge → ZMod 2),
          (l.map (fun x => g₁ x + g₂ x)).sum = (l.map g₁).sum + (l.map g₂).sum := by
        intro l g₁ g₂
        induction l with
        | nil => simp
        | cons x xs ih => simp [ih]; ring
      have h1 : rayP f.1 + rayP f.2 =
          ((mvClosedEdges poly).map fun e =>
            z2 (hitsSeg (mvShear m e.1) (mvShear m e.2) (mvShear m f.1)) +
            z2 (hitsSeg (mvShear m e.1) (mvShear m e.2) (mvShear m f.2))).sum := by
        exact (hsum_add (mvClosedEdges poly) _ _).symm
      have hzero := list_sum_z2_closed
        (fun v => z2 (crossesRay (mvShear m v) (mvShear m f.1) (mvShear m f.2)))
        poly (by omega)
      rw [h1, List.map_congr_left h_each, hsum_add (mvClosedEdges poly)
        (fun e => z2 (segsCross e.1 e.2 f.1 f.2))
        (fun e => z2 (crossesRay (mvShear m e.1) (mvShear m f.1) (mvShear m f.2)) +
                  z2 (crossesRay (mvShear m e.2) (mvShear m f.1) (mvShear m f.2))),
        hzero, add_zero]
    have hswap : ∀ (l₁ l₂ : List MVEdge) (g : MVEdge → MVEdge → ZMod 2),
        (l₁.map fun x => (l₂.map fun y => g x y).sum).sum =
        (l₂.map fun y => (l₁.map fun x => g x y).sum).sum := by
      intro l₁ l₂ g
      induction l₁ with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        clear ih
        induction l₂ with
        | nil => simp
        | cons y ys ih2 =>
          simp only [List.map_cons, List.sum_cons]
          rw [← ih2]; ring
    rw [hswap (mvClosedEdges poly) (mvPathEdges arc) (fun e f => z2 (segsCross e.1 e.2 f.1 f.2)),
        List.map_congr_left hstep]
    exact list_sum_z2_telescope rayP arc harc
  rw [h_arc arc1 harc1 hS_arc1 hdisj1 hno_int1 hno_int1' harc1_ne,
      h_arc arc2 harc2 hS_arc2 hdisj2 hno_int2 hno_int2' harc2_ne,
      hhead, hlast]

-- ============================================================
-- Stage 2: Valid diagrams, passages, interlacing, mvInvariant,
--          mvDetour invariance, and mvFigure11 evaluation
-- ============================================================

private def mvEdgeAt (vs : List MVPlane) (h : 0 < vs.length) (i : Fin vs.length) : MVEdge :=
  (vs[i], vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ h))

private lemma mvClosedEdges_length (vs : List MVPlane) (h : 0 < vs.length) :
    (mvClosedEdges vs).length = vs.length := by
  unfold mvClosedEdges mvPathEdges
  simp only [List.length_zip, List.length_append, List.length_take, List.length_tail]
  omega

private lemma mvClosedEdges_getElem (vs : List MVPlane) (h : 0 < vs.length) (i : ℕ)
    (hi : i < vs.length) :
    (mvClosedEdges vs)[i]'(by rw [mvClosedEdges_length vs h]; exact hi) =
      mvEdgeAt vs h ⟨i, hi⟩ := by
  unfold mvClosedEdges mvPathEdges mvEdgeAt
  simp only [List.getElem_zip, List.getElem_tail]
  have h1 : (vs ++ vs.take 1)[i]'(by simp; omega) = vs[i] := by
    rw [List.getElem_append_left hi]
  have h2 : (vs ++ vs.take 1)[i + 1]'(by simp; omega) =
      vs[(i + 1) % vs.length]'(Nat.mod_lt _ h) := by
    by_cases hlt : i + 1 < vs.length
    · rw [List.getElem_append_left hlt]
      congr 1; exact (Nat.mod_eq_of_lt hlt).symm
    · have heq : i + 1 = vs.length := by omega
      rw [List.getElem_append_right (by omega)]
      simp only [heq, Nat.sub_self, List.getElem_take]
      congr 1; exact (Nat.mod_self vs.length).symm
  exact Prod.ext h1 h2

private lemma mvClosedEdges_eq_map (vs : List MVPlane) (h : 0 < vs.length) :
    mvClosedEdges vs = (List.finRange vs.length).map (mvEdgeAt vs h) := by
  apply List.ext_getElem
  · simp [mvClosedEdges_length vs h]
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_finRange]
    exact mvClosedEdges_getElem vs h i (by simpa [mvClosedEdges_length vs h] using hi1)

private lemma mvEdgeAt_inj (vs : List MVPlane) (h : 0 < vs.length) (hnd : vs.Nodup) :
    Function.Injective (mvEdgeAt vs h) := by
  intro i j hij
  have h1 : vs[i.val] = vs[j.val] := congrArg Prod.fst hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h1)

private lemma mvEdgeAt_ne (vs : List MVPlane) (h3 : 3 ≤ vs.length) (hnd : vs.Nodup)
    (i : Fin vs.length) : (mvEdgeAt vs (by omega) i).1 ≠ (mvEdgeAt vs (by omega) i).2 := by
  intro heq
  have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
  by_cases hlt : i.val + 1 < vs.length
  · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
  · have : i.val + 1 = vs.length := by omega
    rw [this, Nat.mod_self] at hidx; omega

private lemma mvInterpolate_inj {e : MVEdge} (hne : e.1 ≠ e.2) :
    Function.Injective (mvInterpolate e) := by
  intro t u htu
  have h1 : (1 - t) * e.1.1 + t * e.2.1 = (1 - u) * e.1.1 + u * e.2.1 := congrArg Prod.fst htu
  have h2 : (1 - t) * e.1.2 + t * e.2.2 = (1 - u) * e.1.2 + u * e.2.2 := congrArg Prod.snd htu
  have h1' : (t - u) * (e.2.1 - e.1.1) = 0 := by linarith
  have h2' : (t - u) * (e.2.2 - e.1.2) = 0 := by linarith
  by_contra hne_tu
  have htu0 : t - u ≠ 0 := sub_ne_zero.mpr hne_tu
  have hx : e.2.1 - e.1.1 = 0 := (mul_eq_zero.mp h1').resolve_left htu0
  have hy : e.2.2 - e.1.2 = 0 := (mul_eq_zero.mp h2').resolve_left htu0
  exact hne (Prod.ext (by linarith) (by linarith))

/-- Unique intersection point of the lines extending two edges with nonzero determinant. -/
private noncomputable def mvLineInter (e f : MVEdge) : MVPlane :=
  let t := ((f.1.1 - e.1.1) * (f.2.2 - f.1.2) - (f.1.2 - e.1.2) * (f.2.1 - f.1.1)) / mvDet e f
  mvInterpolate e t

private lemma mvLineInter_eq {e f : MVEdge} (hdet : mvDet e f ≠ 0) {t u : ℝ}
    (h : mvInterpolate e t = mvInterpolate f u) :
    mvLineInter e f = mvInterpolate e t := by
  unfold mvLineInter
  dsimp only
  congr 1
  have h1 : (1 - t) * e.1.1 + t * e.2.1 = (1 - u) * f.1.1 + u * f.2.1 := congrArg Prod.fst h
  have h2 : (1 - t) * e.1.2 + t * e.2.2 = (1 - u) * f.1.2 + u * f.2.2 := congrArg Prod.snd h
  rw [div_eq_iff hdet]
  unfold mvDet
  have h1' : (f.1.1 - e.1.1) - t * (e.2.1 - e.1.1) + u * (f.2.1 - f.1.1) = 0 := by linarith
  have h2' : (f.1.2 - e.1.2) - t * (e.2.2 - e.1.2) + u * (f.2.2 - f.1.2) = 0 := by linarith
  have hcomb : (f.2.2 - f.1.2) * ((f.1.1 - e.1.1) - t * (e.2.1 - e.1.1) + u * (f.2.1 - f.1.1)) -
      (f.2.1 - f.1.1) * ((f.1.2 - e.1.2) - t * (e.2.2 - e.1.2) + u * (f.2.2 - f.1.2)) = 0 := by
    rw [h1', h2']; ring
  linarith

private noncomputable def mvCrossings (d : MVDiagram) : Finset MVPlane :=
  let edges := (mvClosedEdges d.vertices).toFinset
  ((edges ×ˢ edges).image (fun ef => mvLineInter ef.1 ef.2)).filter
    (fun p => mvDoublePoint (mvClosedEdges d.vertices) p)

private lemma mem_mvCrossings_iff {d : MVDiagram} (hd : d.Valid) (p : MVPlane) :
    p ∈ mvCrossings d ↔ mvDoublePoint (mvClosedEdges d.vertices) p := by
  unfold mvCrossings
  simp only [Finset.mem_filter, and_iff_right_iff_imp]
  intro hdp
  rcases hdp with ⟨e, he, f, hf, hef, ⟨t, ht0, ht1, hte⟩, ⟨u, hu0, hu1, huf⟩⟩
  have hdet : mvDet e f ≠ 0 :=
    (hd.2.2.2.1 e he f hf hef p ⟨t, ht0, ht1, hte⟩ ⟨u, hu0, hu1, huf⟩).1
  refine Finset.mem_image.mpr ⟨(e, f), Finset.mem_product.mpr
    ⟨List.mem_toFinset.mpr he, List.mem_toFinset.mpr hf⟩, ?_⟩
  rw [mvLineInter_eq hdet (hte.trans huf.symm), hte]

private def passLt {n : ℕ} (a b : Fin n × ℝ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

private lemma passLt_asymm {n : ℕ} {a b : Fin n × ℝ} (h : passLt a b) : ¬ passLt b a := by
  rcases h with h1 | ⟨h1, h2⟩ <;> rintro (h3 | ⟨h3, h4⟩)
  · exact lt_asymm h1 h3
  · exact ne_of_lt h1 h3.symm
  · exact ne_of_lt h3 h1.symm
  · exact lt_asymm h2 h4

private lemma passLt_trans {n : ℕ} {a b c : Fin n × ℝ} (h1 : passLt a b) (h2 : passLt b c) :
    passLt a c := by
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (h1.symm ▸ h2)
  · exact Or.inr ⟨h1.trans h2, lt_trans h1' h2'⟩

private lemma passLt_trichotomy {n : ℕ} (a b : Fin n × ℝ) :
    passLt a b ∨ a = b ∨ passLt b a := by
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy a.2 b.2 with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h, h2⟩)
    · exact Or.inr (Or.inl (Prod.ext h h2))
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, h2⟩))
  · exact Or.inr (Or.inr (Or.inl h))

private def isPassage (d : MVDiagram) (h : 0 < d.vertices.length) (p : MVPlane)
    (a : Fin d.vertices.length × ℝ) : Prop :=
  0 < a.2 ∧ a.2 < 1 ∧ mvInterpolate (mvEdgeAt d.vertices h a.1) a.2 = p

private lemma valid_doublePoint_passages {d : MVDiagram} (hd : d.Valid) {p : MVPlane}
    (hp : mvDoublePoint (mvClosedEdges d.vertices) p) :
    ∃ a₁ a₂ : Fin d.vertices.length × ℝ,
      passLt a₁ a₂ ∧
      (∀ a, isPassage d (by have := hd.1; omega) p a ↔ a = a₁ ∨ a = a₂) := by
  have hpos : 0 < d.vertices.length := by have := hd.1; omega
  rcases hp with ⟨e, he, f, hf, hef, hpe, hpf⟩
  rw [mvClosedEdges_eq_map d.vertices hpos] at he hf
  rcases List.mem_map.mp he with ⟨i, _, rfl⟩
  rcases List.mem_map.mp hf with ⟨j, _, rfl⟩
  have hij : i ≠ j := fun h => hef (by rw [h])
  rcases hpe with ⟨t, ht0, ht1, htp⟩
  rcases hpf with ⟨u, hu0, hu1, hup⟩
  have hmem_i : mvEdgeAt d.vertices hpos i ∈ mvClosedEdges d.vertices := by
    rw [mvClosedEdges_eq_map d.vertices hpos]; exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  have hmem_j : mvEdgeAt d.vertices hpos j ∈ mvClosedEdges d.vertices := by
    rw [mvClosedEdges_eq_map d.vertices hpos]; exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  have hunique : ∀ a : Fin d.vertices.length × ℝ, isPassage d hpos p a ↔ a = (i, t) ∨ a = (j, u) := by
    intro a
    constructor
    · rintro ⟨ha0, ha1, hap⟩
      have hmem_a : mvEdgeAt d.vertices hpos a.1 ∈ mvClosedEdges d.vertices := by
        rw [mvClosedEdges_eq_map d.vertices hpos]; exact List.mem_map.mpr ⟨a.1, List.mem_finRange a.1, rfl⟩
      have h2 := (hd.2.2.2.1 _ hmem_i _ hmem_j hef p ⟨t, ht0, ht1, htp⟩ ⟨u, hu0, hu1, hup⟩).2
        _ hmem_a ⟨a.2, ha0, ha1, hap⟩
      rcases h2 with h2 | h2
      · have hi : a.1 = i := mvEdgeAt_inj d.vertices hpos hd.2.1 h2
        left
        refine Prod.ext hi ?_
        rw [hi] at hap
        exact mvInterpolate_inj (mvEdgeAt_ne d.vertices hd.1 hd.2.1 i) (hap.trans htp.symm)
      · have hj : a.1 = j := mvEdgeAt_inj d.vertices hpos hd.2.1 h2
        right
        refine Prod.ext hj ?_
        rw [hj] at hap
        exact mvInterpolate_inj (mvEdgeAt_ne d.vertices hd.1 hd.2.1 j) (hap.trans hup.symm)
    · rintro (rfl | rfl)
      · exact ⟨ht0, ht1, htp⟩
      · exact ⟨hu0, hu1, hup⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨(i, t), (j, u), Or.inl hlt, hunique⟩
  · exact ⟨(j, u), (i, t), Or.inl hgt, fun a => by rw [hunique, or_comm]⟩

private def interlaces (d : MVDiagram) (p q : MVPlane) : Prop :=
  ∃ (h : 0 < d.vertices.length) (a₁ a₂ b₁ b₂ : Fin d.vertices.length × ℝ),
    isPassage d h p a₁ ∧ isPassage d h p a₂ ∧ isPassage d h q b₁ ∧ isPassage d h q b₂ ∧
    passLt a₁ a₂ ∧ passLt b₁ b₂ ∧
    ((passLt a₁ b₁ ∧ passLt b₁ a₂ ∧ passLt a₂ b₂) ∨
     (passLt b₁ a₁ ∧ passLt a₁ b₂ ∧ passLt b₂ a₂))

private lemma interlaces_symm (d : MVDiagram) (p q : MVPlane) :
    interlaces d p q ↔ interlaces d q p := by
  constructor <;> rintro ⟨h, a₁, a₂, b₁, b₂, ha1, ha2, hb1, hb2, ha, hb, hor⟩
  · exact ⟨h, b₁, b₂, a₁, a₂, hb1, hb2, ha1, ha2, hb, ha, hor.symm⟩
  · exact ⟨h, b₁, b₂, a₁, a₂, hb1, hb2, ha1, ha2, hb, ha, hor.symm⟩

private noncomputable def mvInvariant (d : MVDiagram) : ZMod 2 :=
  ∑ p ∈ (mvCrossings d).filter (fun p => d.label p = some 1),
    ∑ q ∈ (mvCrossings d).filter (fun q => d.label q = some 2),
      z2 (interlaces d p q)

private lemma mvInvariant_swap (d : MVDiagram) :
    mvInvariant d =
      ∑ q ∈ (mvCrossings d).filter (fun q => d.label q = some 2),
        ∑ p ∈ (mvCrossings d).filter (fun p => d.label p = some 1),
          z2 (interlaces d q p) := by
  unfold mvInvariant
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  exact z2_congr (interlaces_symm d p q)

-- Helper: mvClosedEdges (mvJoin rest arc) = mvPathEdges rest ++ mvPathEdges arc
private lemma mvPathEdges_length (vs : List MVPlane) :
    (mvPathEdges vs).length = vs.length - 1 := by
  unfold mvPathEdges
  simp only [List.length_zip, List.length_tail]
  omega

private lemma mvPathEdges_getElem (vs : List MVPlane) (i : ℕ) (hi : i < vs.length - 1) :
    (mvPathEdges vs)[i]'(by rw [mvPathEdges_length]; exact hi) =
      (vs[i]'(by omega), vs[i + 1]'(by omega)) := by
  unfold mvPathEdges
  simp only [List.getElem_zip, List.getElem_tail]

private lemma mvJoin_length (rest arc : List MVPlane) :
    (mvJoin rest arc).length = (rest.length - 1) + (arc.length - 1) := by
  unfold mvJoin
  simp only [List.length_append, List.length_dropLast]

private lemma mvClosedEdges_mvJoin {rest arc : List MVPlane} (hc : mvCuts rest arc) :
    mvClosedEdges (mvJoin rest arc) = mvPathEdges rest ++ mvPathEdges arc := by
  rcases hc with ⟨hrest, harc, hlast_head, hhead_last⟩
  have hpos : 0 < (mvJoin rest arc).length := by rw [mvJoin_length]; omega
  apply List.ext_getElem
  · rw [mvClosedEdges_length _ hpos, List.length_append, mvPathEdges_length, mvPathEdges_length, mvJoin_length]
  · intro i hi1 hi2
    rw [mvClosedEdges_getElem _ hpos i (by rwa [mvClosedEdges_length _ hpos] at hi1)]
    unfold mvEdgeAt
    have hR : (mvPathEdges rest).length = rest.length - 1 := mvPathEdges_length rest
    have hA : (mvPathEdges arc).length = arc.length - 1 := mvPathEdges_length arc
    have hrest_last : rest[rest.length - 1]'(by omega) = arc[0]'(by omega) := by
      have h1 : rest.getLast? = some (rest[rest.length - 1]'(by omega)) := by
        rw [List.getLast?_eq_some_getLast (by intro h; simp [h] at hrest)]
        simp [List.getLast_eq_getElem]
      have h2 : arc.head? = some (arc[0]'(by omega)) := by
        cases arc with
        | nil => simp at harc
        | cons a as => simp
      rw [h1, h2] at hlast_head
      exact Option.some.inj hlast_head
    have harc_last : arc[arc.length - 1]'(by omega) = rest[0]'(by omega) := by
      have h1 : arc.getLast? = some (arc[arc.length - 1]'(by omega)) := by
        rw [List.getLast?_eq_some_getLast (by intro h; simp [h] at harc)]
        simp [List.getLast_eq_getElem]
      have h2 : rest.head? = some (rest[0]'(by omega)) := by
        cases rest with
        | nil => simp at hrest
        | cons r rs => simp
      rw [h1, h2] at hhead_last
      exact Option.some.inj hhead_last
    by_cases hlt : i < rest.length - 1
    · rw [List.getElem_append_left (by omega), mvPathEdges_getElem rest i hlt]
      refine Prod.ext ?_ ?_
      · dsimp only
        have : (mvJoin rest arc)[i]'(by rw [mvJoin_length]; omega) = rest[i]'(by omega) := by
          unfold mvJoin
          rw [List.getElem_append_left (by simp; omega), List.getElem_dropLast]
        exact this
      · dsimp only
        have hmod : (i + 1) % (mvJoin rest arc).length = i + 1 :=
          Nat.mod_eq_of_lt (by rw [mvJoin_length]; omega)
        simp only [hmod]
        by_cases hlt2 : i + 1 < rest.length - 1
        · unfold mvJoin
          rw [List.getElem_append_left (by simp; omega), List.getElem_dropLast]
        · have hi_eq : i + 1 = rest.length - 1 := by omega
          have : (mvJoin rest arc)[i + 1]'(by rw [mvJoin_length]; omega) = arc[0]'(by omega) := by
            unfold mvJoin
            rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_dropLast, hi_eq, Nat.sub_self, List.getElem_dropLast]
          rw [this, ← hrest_last]
          congr 1; omega
    · have hi_ge : rest.length - 1 ≤ i := by omega
      have hj : i - (rest.length - 1) < arc.length - 1 := by
        rw [mvClosedEdges_length _ hpos, mvJoin_length] at hi1; omega
      have hrhs : (mvPathEdges rest ++ mvPathEdges arc)[i]'hi2 =
          (mvPathEdges arc)[i - (rest.length - 1)]'(by rw [hA]; exact hj) := by
        rw [List.getElem_append_right (by omega)]
        congr 1; omega
      rw [hrhs, mvPathEdges_getElem arc (i - (rest.length - 1)) hj]
      refine Prod.ext ?_ ?_
      · dsimp only
        have : (mvJoin rest arc)[i]'(by rw [mvJoin_length]; omega) = arc[i - (rest.length - 1)]'(by omega) := by
          unfold mvJoin
          rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_dropLast, List.getElem_dropLast]
        exact this
      · dsimp only
        by_cases hlast_i : i + 1 < (mvJoin rest arc).length
        · have hmod : (i + 1) % (mvJoin rest arc).length = i + 1 := Nat.mod_eq_of_lt hlast_i
          simp only [hmod]
          unfold mvJoin
          rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_dropLast, List.getElem_dropLast]
          congr 1; omega
        · have hi_eq : i + 1 = (mvJoin rest arc).length := by
            rw [mvClosedEdges_length _ hpos] at hi1; omega
          have hmod : (i + 1) % (mvJoin rest arc).length = 0 := by rw [hi_eq, Nat.mod_self]
          simp only [hmod]
          have hj_eq : i - (rest.length - 1) + 1 = arc.length - 1 := by
            rw [mvJoin_length] at hi_eq; omega
          have : (mvJoin rest arc)[0]'(by rw [mvJoin_length]; omega) = rest[0]'(by omega) := by
            unfold mvJoin
            rw [List.getElem_append_left (by simp; omega), List.getElem_dropLast]
          rw [this, ← harc_last]
          congr 1; omega

-- Helper: mvFigure11 0 0 0 and mvFigure11 0 1 2 invariant values
private lemma mvInvariant_figure11_000 : mvInvariant (mvFigure11 0 0 0) = 0 := by
  unfold mvInvariant
  have hemp : ((mvCrossings (mvFigure11 0 0 0)).filter
      (fun p => (mvFigure11 0 0 0).label p = some 1)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p _
    unfold mvFigure11
    dsimp
    split_ifs <;> simp
  rw [hemp, Finset.sum_empty]

private lemma mvFigure11_edges (left right bottom : MVType) :
    mvClosedEdges (mvFigure11 left right bottom).vertices =
      [((-4, 1), (4, 1)), ((4, 1), (2, -5)), ((2, -5), (-4, 4)),
       ((-4, 4), (4, 4)), ((4, 4), (-2, -5)), ((-2, -5), (-4, 1))] := by
  unfold mvFigure11 mvClosedEdges mvPathEdges
  rfl

private lemma mvFigure11_dp_right (left right bottom : MVType) :
    mvDoublePoint (mvClosedEdges (mvFigure11 left right bottom).vertices) (2, 1) := by
  rw [mvFigure11_edges]
  refine ⟨((-4, 1), (4, 1)), by simp, ((4, 4), (-2, -5)), by simp, by norm_num, ?_, ?_⟩
  · refine ⟨3/4, by norm_num, by norm_num, ?_⟩
    unfold mvInterpolate; norm_num
  · refine ⟨1/3, by norm_num, by norm_num, ?_⟩
    unfold mvInterpolate; norm_num

private lemma mvFigure11_dp_bottom (left right bottom : MVType) :
    mvDoublePoint (mvClosedEdges (mvFigure11 left right bottom).vertices) (0, -2) := by
  rw [mvFigure11_edges]
  refine ⟨((2, -5), (-4, 4)), by simp, ((4, 4), (-2, -5)), by simp, by norm_num, ?_, ?_⟩
  · refine ⟨1/3, by norm_num, by norm_num, ?_⟩
    unfold mvInterpolate; norm_num
  · refine ⟨2/3, by norm_num, by norm_num, ?_⟩
    unfold mvInterpolate; norm_num

private lemma mvInvariant_figure11_012 : mvInvariant (mvFigure11 0 1 2) = 1 := by
  unfold mvInvariant
  have h1 : (mvCrossings (mvFigure11 0 1 2)).filter
      (fun p => (mvFigure11 0 1 2).label p = some 1) = {(2, 1)} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hlab⟩
      unfold mvFigure11 at hlab; dsimp at hlab
      split_ifs at hlab with h1 h2 h3
      · simp at hlab
      · exact h2
      · simp at hlab
    · rintro rfl
      refine ⟨?_, ?_⟩
      · unfold mvCrossings
        simp only [Finset.mem_filter]
        refine ⟨?_, mvFigure11_dp_right 0 1 2⟩
        rw [mvFigure11_edges]
        refine Finset.mem_image.mpr ⟨(((-4, 1), (4, 1)), ((4, 4), (-2, -5))), ?_, ?_⟩
        · simp
        · unfold mvLineInter mvDet mvInterpolate; norm_num
      · unfold mvFigure11; dsimp; norm_num
  have h2 : (mvCrossings (mvFigure11 0 1 2)).filter
      (fun p => (mvFigure11 0 1 2).label p = some 2) = {(0, -2)} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hlab⟩
      unfold mvFigure11 at hlab; dsimp at hlab
      split_ifs at hlab with h1 h2 h3
      · simp at hlab
      · simp at hlab
      · exact h3
    · rintro rfl
      refine ⟨?_, ?_⟩
      · unfold mvCrossings
        simp only [Finset.mem_filter]
        refine ⟨?_, mvFigure11_dp_bottom 0 1 2⟩
        rw [mvFigure11_edges]
        refine Finset.mem_image.mpr ⟨(((2, -5), (-4, 4)), ((4, 4), (-2, -5))), ?_, ?_⟩
        · simp
        · unfold mvLineInter mvDet mvInterpolate; norm_num
      · unfold mvFigure11; dsimp; norm_num
  rw [h1, h2, Finset.sum_singleton, Finset.sum_singleton]
  have hint : interlaces (mvFigure11 0 1 2) (2, 1) (0, -2) := by
    have hlen : (mvFigure11 0 1 2).vertices.length = 6 := rfl
    refine ⟨by omega, (⟨0, by omega⟩, 3/4), (⟨4, by omega⟩, 1/3),
      (⟨2, by omega⟩, 1/3), (⟨4, by omega⟩, 2/3), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨by norm_num, by norm_num, ?_⟩
      simp [mvEdgeAt, mvFigure11, mvInterpolate]; norm_num
    · refine ⟨by norm_num, by norm_num, ?_⟩
      simp [mvEdgeAt, mvFigure11, mvInterpolate]; norm_num
    · refine ⟨by norm_num, by norm_num, ?_⟩
      simp [mvEdgeAt, mvFigure11, mvInterpolate]; norm_num
    · refine ⟨by norm_num, by norm_num, ?_⟩
      simp [mvEdgeAt, mvFigure11, mvInterpolate]; norm_num
    · left; simp
    · left; simp
    · left; refine ⟨Or.inl (by simp), Or.inl (by simp), Or.inr ⟨rfl, by norm_num⟩⟩
  unfold z2
  simp [hint]

-- ============================================================
-- Stage 2c: mvDetour invariance of mvInvariant
-- ============================================================

private lemma mvEdgeAt_mvJoin_left {rest arc : List MVPlane} (hc : mvCuts rest arc)
    (i : ℕ) (hi : i < rest.length - 1) :
    mvEdgeAt (mvJoin rest arc) (by rw [mvJoin_length]; rcases hc with ⟨_h1, _h2, _⟩; omega)
      ⟨i, by rw [mvJoin_length]; rcases hc with ⟨_h1, _h2, _⟩; omega⟩ =
    (mvPathEdges rest)[i]'(by rw [mvPathEdges_length]; exact hi) := by
  have hpos : 0 < (mvJoin rest arc).length := by rw [mvJoin_length]; rcases hc with ⟨_h1, _h2, _⟩; omega
  have h1 := mvClosedEdges_getElem (mvJoin rest arc) hpos i (by rw [mvJoin_length]; rcases hc with ⟨_h1, _h2, _⟩; omega)
  rw [← h1]
  have hce := mvClosedEdges_mvJoin hc
  have : (mvClosedEdges (mvJoin rest arc))[i]'(by rw [mvClosedEdges_length _ hpos, mvJoin_length]; rcases hc with ⟨_h1, _h2, _⟩; omega) =
      (mvPathEdges rest ++ mvPathEdges arc)[i]'(by rw [List.length_append, mvPathEdges_length]; omega) := by
    simp [hce]
  rw [this, List.getElem_append_left (by rw [mvPathEdges_length]; exact hi)]

private lemma mvEdgeAt_mvJoin_right {rest arc : List MVPlane} (hc : mvCuts rest arc)
    (j : ℕ) (hj : j < arc.length - 1) :
    mvEdgeAt (mvJoin rest arc) (by rw [mvJoin_length]; rcases hc with ⟨_h1, _h2, _⟩; omega)
      ⟨rest.length - 1 + j, by rw [mvJoin_length]; rcases hc with ⟨_h1, _h2, _⟩; omega⟩ =
    (mvPathEdges arc)[j]'(by rw [mvPathEdges_length]; exact hj) := by
  have hpos : 0 < (mvJoin rest arc).length := by rw [mvJoin_length]; rcases hc with ⟨_h1, _h2, _⟩; omega
  have h1 := mvClosedEdges_getElem (mvJoin rest arc) hpos (rest.length - 1 + j)
    (by rw [mvJoin_length]; rcases hc with ⟨_h1, _h2, _⟩; omega)
  rw [← h1]
  have hce := mvClosedEdges_mvJoin hc
  have : (mvClosedEdges (mvJoin rest arc))[rest.length - 1 + j]'(by rw [mvClosedEdges_length _ hpos, mvJoin_length]; rcases hc with ⟨_h1, _h2, _⟩; omega) =
      (mvPathEdges rest ++ mvPathEdges arc)[rest.length - 1 + j]'(by rw [List.length_append, mvPathEdges_length, mvPathEdges_length]; omega) := by
    simp [hce]
  rw [this, List.getElem_append_right (by rw [mvPathEdges_length]; omega)]
  congr 1; rw [mvPathEdges_length]; omega


private lemma mvEdgeAt_d_left {d : MVDiagram} {rest arc : List MVPlane}
    (hc : mvCuts rest arc) (hverts : d.vertices = mvJoin rest arc)
    (hpos : 0 < d.vertices.length) (i : ℕ) (hi : i < rest.length - 1) :
    mvEdgeAt d.vertices hpos ⟨i, by rw [hverts, mvJoin_length]; rcases hc with ⟨_h1, _h2, _⟩; omega⟩ =
    (mvPathEdges rest)[i]'(by rw [mvPathEdges_length]; exact hi) := by
  rcases d with ⟨vs, lab⟩; dsimp only at hverts hpos ⊢; subst hverts
  exact mvEdgeAt_mvJoin_left hc i hi

private lemma mvEdgeAt_d_right {d : MVDiagram} {rest arc : List MVPlane}
    (hc : mvCuts rest arc) (hverts : d.vertices = mvJoin rest arc)
    (hpos : 0 < d.vertices.length) (j : ℕ) (hj : j < arc.length - 1) :
    mvEdgeAt d.vertices hpos ⟨rest.length - 1 + j, by rw [hverts, mvJoin_length]; rcases hc with ⟨_h1, _h2, _⟩; omega⟩ =
    (mvPathEdges arc)[j]'(by rw [mvPathEdges_length]; exact hj) := by
  rcases d with ⟨vs, lab⟩; dsimp only at hverts hpos ⊢; subst hverts
  exact mvEdgeAt_mvJoin_right hc j hj

private lemma mvInterior_sub_right {e : MVEdge} {t₁ : ℝ} (_ht1_0 : 0 < t₁) (ht1_1 : t₁ < 1) (p : MVPlane) :
    mvInterior (mvInterpolate e t₁, e.2) p ↔ ∃ t : ℝ, t₁ < t ∧ t < 1 ∧ mvInterpolate e t = p := by
  constructor
  · rintro ⟨s, hs0, hs1, h⟩
    refine ⟨t₁ + s * (1 - t₁), by nlinarith, by nlinarith, ?_⟩
    rw [← h]; unfold mvInterpolate
    exact Prod.ext (by ring) (by ring)
  · rintro ⟨t, ht0, ht1, h⟩
    have hpos : 0 < 1 - t₁ := by linarith
    refine ⟨(t - t₁) / (1 - t₁), div_pos (by linarith) hpos, (div_lt_one hpos).mpr (by linarith), ?_⟩
    rw [← h]; unfold mvInterpolate
    have hne : 1 - t₁ ≠ 0 := ne_of_gt hpos
    exact Prod.ext (by dsimp; field_simp [hne]; ring) (by dsimp; field_simp [hne]; ring)

private lemma mvInterior_sub_left {e : MVEdge} {t₂ : ℝ} (ht2_0 : 0 < t₂) (_ht2_1 : t₂ < 1) (p : MVPlane) :
    mvInterior (e.1, mvInterpolate e t₂) p ↔ ∃ t : ℝ, 0 < t ∧ t < t₂ ∧ mvInterpolate e t = p := by
  constructor
  · rintro ⟨s, hs0, hs1, h⟩
    refine ⟨s * t₂, by nlinarith, by nlinarith, ?_⟩
    rw [← h]; unfold mvInterpolate
    exact Prod.ext (by ring) (by ring)
  · rintro ⟨t, ht0, ht1, h⟩
    refine ⟨t / t₂, div_pos ht0 ht2_0, (div_lt_one ht2_0).mpr ht1, ?_⟩
    rw [← h]; unfold mvInterpolate
    have hne : t₂ ≠ 0 := ne_of_gt ht2_0
    exact Prod.ext (by dsimp; field_simp [hne]; ring) (by dsimp; field_simp [hne]; ring)

private lemma mvPassage_in_rest_of_ne_color {d : MVDiagram} {rest arc : List MVPlane}
    {color c : MVType} (hd : d.Valid) (hc : mvCuts rest arc)
    (hverts : d.vertices = mvJoin rest arc) (harc : mvArcHasType d arc color)
    (hne : c ≠ color) {p : MVPlane} (hp : d.label p = some c)
    {a : Fin d.vertices.length × ℝ} (ha : isPassage d (by have := hd.1; omega) p a) :
    a.1.val < rest.length - 1 := by
  by_contra hge
  have hge' : rest.length - 1 ≤ a.1.val := by omega
  have hlen : d.vertices.length = (rest.length - 1) + (arc.length - 1) := by rw [hverts, mvJoin_length]
  have hj : a.1.val - (rest.length - 1) < arc.length - 1 := by have := a.1.isLt; omega
  have hpos : 0 < d.vertices.length := by have := hd.1; omega
  have hedge : mvEdgeAt d.vertices hpos a.1 = (mvPathEdges arc)[a.1.val - (rest.length - 1)]'(by rw [mvPathEdges_length]; exact hj) := by
    have h1 := mvEdgeAt_d_right hc hverts hpos (a.1.val - (rest.length - 1)) hj
    have hidx : a.1 = ⟨rest.length - 1 + (a.1.val - (rest.length - 1)), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    exact (congrArg (mvEdgeAt d.vertices hpos) hidx).trans h1
  have htrace : p ∈ mvTrace (mvPathEdges arc) := by
    refine ⟨(mvPathEdges arc)[a.1.val - (rest.length - 1)]'(by rw [mvPathEdges_length]; exact hj),
      List.getElem_mem _, a.2, le_of_lt ha.1, le_of_lt ha.2.1, ?_⟩
    rw [← hedge]; exact ha.2.2
  exact hne (harc p htrace c hp)

/-- Key bridge: for a diagram d = mvJoin rest arc, a color-c2 crossing q on rest, and the
sub-polygon poly from b1 to b2 along rest, the mod-2 sum of interlacing color-c1 crossings
not in mvDoublePoint (mvPathEdges rest) equals the double sum of segsCross over poly x arc. -/
private lemma mvDetour_arc_sum_eq {d : MVDiagram} {rest arc : List MVPlane}
    {c1 c2 : MVType} (hd : d.Valid) (hc : mvCuts rest arc)
    (hverts : d.vertices = mvJoin rest arc) (harc : mvArcHasType d arc c1)
    (_hc12 : c1 ≠ c2)
    {q : MVPlane} (hq_dp : mvDoublePoint (mvPathEdges rest) q) (_hq_lab : d.label q = some c2)
    {i₁ i₂ : ℕ} {t₁ t₂ : ℝ}
    (hi12 : i₁ < i₂) (hi2R : i₂ < rest.length - 1)
    (ht1_0 : 0 < t₁) (ht1_1 : t₁ < 1) (ht2_0 : 0 < t₂) (ht2_1 : t₂ < 1)
    (hq1 : mvInterpolate ((mvPathEdges rest)[i₁]'(by rw [mvPathEdges_length]; omega)) t₁ = q)
    (hq2 : mvInterpolate ((mvPathEdges rest)[i₂]'(by rw [mvPathEdges_length]; omega)) t₂ = q) :
    let poly : List MVPlane := q :: (rest.drop (i₁ + 1)).take (i₂ - i₁)
    (∑ p ∈ ((mvCrossings d).filter (fun p => d.label p = some c1 ∧ ¬ mvDoublePoint (mvPathEdges rest) p)),
        z2 (interlaces d p q)) =
      ((mvClosedEdges poly).map fun ep =>
        ((mvPathEdges arc).map fun f => z2 (segsCross ep.1 ep.2 f.1 f.2)).sum).sum := by
  intro poly
  have hpos : 0 < d.vertices.length := by have := hd.1; omega
  have hR_le : rest.length - 1 ≤ d.vertices.length := by
    rw [hverts, mvJoin_length]; omega
  have hpoly_len : poly.length = i₂ - i₁ + 1 := by
    dsimp [poly]
    simp only [List.length_take, List.length_drop]
    omega
  have hpoly_pos : 0 < poly.length := by omega
  have hpoly_get0 : poly[0]'hpoly_pos = q := rfl
  have hpoly_getS : ∀ k (hk : 1 ≤ k) (hk2 : k ≤ i₂ - i₁),
      poly[k]'(by omega) = rest[i₁ + k]'(by omega) := by
    intro k hk hk2
    cases k with
    | zero => omega
    | succ m =>
      dsimp [poly]
      simp only [List.getElem_take, List.getElem_drop]
      congr 1; omega
  have hpoly_edge0 : mvEdgeAt poly hpoly_pos ⟨0, hpoly_pos⟩ =
      (q, rest[i₁ + 1]'(by omega)) := by
    unfold mvEdgeAt
    refine Prod.ext hpoly_get0 ?_
    have hmod : (0 + 1) % poly.length = 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hmod]
    exact hpoly_getS 1 (by omega) (by omega)
  have hpoly_edge_mid : ∀ k (hk1 : 1 ≤ k) (hk2 : k < i₂ - i₁),
      mvEdgeAt poly hpoly_pos ⟨k, by omega⟩ =
        (mvPathEdges rest)[i₁ + k]'(by rw [mvPathEdges_length]; omega) := by
    intro k hk1 hk2
    unfold mvEdgeAt
    rw [mvPathEdges_getElem rest (i₁ + k) (by omega)]
    refine Prod.ext (hpoly_getS k hk1 (by omega)) ?_
    have hmod : (k + 1) % poly.length = k + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hmod]
    show poly[k + 1]'(by omega) = rest[i₁ + k + 1]'(by omega)
    exact (hpoly_getS (k + 1) (by omega) (by omega)).trans (by congr 1)
  have hpoly_edge_last : mvEdgeAt poly hpoly_pos ⟨i₂ - i₁, by omega⟩ =
      (rest[i₂]'(by omega), q) := by
    unfold mvEdgeAt
    refine Prod.ext ?_ ?_
    · show poly[i₂ - i₁]'(by omega) = rest[i₂]'(by omega)
      rw [hpoly_getS (i₂ - i₁) (by omega) (le_refl _)]; congr 1; omega
    · have hmod : (i₂ - i₁ + 1) % poly.length = 0 := by
        have : i₂ - i₁ + 1 = poly.length := by omega
        rw [this, Nat.mod_self]
      simp only [hmod]
      exact hpoly_get0
  -- Characterize interior of poly edges as passages strictly between b₁ and b₂
  let b₁ : Fin d.vertices.length × ℝ := (⟨i₁, by omega⟩, t₁)
  let b₂ : Fin d.vertices.length × ℝ := (⟨i₂, by omega⟩, t₂)
  have hb1_pass : isPassage d hpos q b₁ := by
    refine ⟨ht1_0, ht1_1, ?_⟩
    rw [mvEdgeAt_d_left hc hverts hpos i₁ (by omega)]; exact hq1
  have hb2_pass : isPassage d hpos q b₂ := by
    refine ⟨ht2_0, ht2_1, ?_⟩
    rw [mvEdgeAt_d_left hc hverts hpos i₂ hi2R]; exact hq2
  have hb12 : passLt b₁ b₂ := Or.inl (by show i₁ < i₂; exact hi12)
  have hq_valid_dp : mvDoublePoint (mvClosedEdges d.vertices) q := by
    have hce : mvClosedEdges d.vertices = mvPathEdges rest ++ mvPathEdges arc := by
      rw [hverts]; exact mvClosedEdges_mvJoin hc
    rcases hq_dp with ⟨e1, he1, e2, he2, hne, hi1, hi2⟩
    exact ⟨e1, by rw [hce]; exact List.mem_append_left _ he1,
           e2, by rw [hce]; exact List.mem_append_left _ he2, hne, hi1, hi2⟩
  have hq_pass_iff : ∀ a, isPassage d hpos q a ↔ a = b₁ ∨ a = b₂ := by
    obtain ⟨a₁, a₂, ha12, hiff⟩ := valid_doublePoint_passages hd hq_valid_dp
    have h1 := (hiff b₁).mp hb1_pass
    have h2 := (hiff b₂).mp hb2_pass
    have hne : b₁ ≠ b₂ := fun h => passLt_asymm hb12 (h ▸ hb12)
    have hpair : (a₁ = b₁ ∧ a₂ = b₂) := by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · exact ⟨h1.symm, h2.symm⟩
      · exact absurd ha12 (passLt_asymm (h1 ▸ h2 ▸ hb12))
      · exact absurd (h1.trans h2.symm) hne
    rw [← hpair.1, ← hpair.2]; exact hiff
  have hpoly_int_iff : ∀ (k : Fin poly.length) (p : MVPlane),
      mvInterior (mvEdgeAt poly hpoly_pos k) p ↔
        ∃ t : ℝ, isPassage d hpos p (⟨i₁ + k.val, by omega⟩, t) ∧
          passLt b₁ (⟨i₁ + k.val, by omega⟩, t) ∧ passLt (⟨i₁ + k.val, by omega⟩, t) b₂ := by
    intro k p
    by_cases hk0 : k.val = 0
    · have hk_eq : k = ⟨0, hpoly_pos⟩ := Fin.ext hk0
      rw [hk_eq, hpoly_edge0]
      have hedge_i1 : mvEdgeAt d.vertices hpos ⟨i₁, by omega⟩ =
          (mvPathEdges rest)[i₁]'(by rw [mvPathEdges_length]; omega) :=
        mvEdgeAt_d_left hc hverts hpos i₁ (by omega)
      have hedge_eq : (q, rest[i₁ + 1]'(by omega)) =
          (mvInterpolate (mvEdgeAt d.vertices hpos ⟨i₁, by omega⟩) t₁,
           (mvEdgeAt d.vertices hpos ⟨i₁, by omega⟩).2) := by
        rw [hedge_i1, hq1, mvPathEdges_getElem rest i₁ (by omega)]
      rw [hedge_eq, mvInterior_sub_right ht1_0 ht1_1]
      constructor
      · rintro ⟨t, ht0, ht1, hp⟩
        refine ⟨t, ⟨by linarith, ht1, ?_⟩, Or.inr ⟨Fin.ext (by dsimp), ht0⟩, Or.inl (by show i₁ + 0 < i₂; omega)⟩
        simpa using hp
      · rintro ⟨t, ⟨_, ht1, hp⟩, hlt1, _⟩
        have ht0 : t₁ < t := by
          rcases hlt1 with h | ⟨_, h⟩
          · exact absurd h (lt_irrefl _)
          · exact h
        exact ⟨t, ht0, ht1, by simpa using hp⟩
    · by_cases hkl : k.val = i₂ - i₁
      · have hk_eq : k = ⟨i₂ - i₁, by omega⟩ := Fin.ext hkl
        rw [hk_eq, hpoly_edge_last]
        have hedge_i2 : mvEdgeAt d.vertices hpos ⟨i₂, by omega⟩ =
            (mvPathEdges rest)[i₂]'(by rw [mvPathEdges_length]; omega) :=
          mvEdgeAt_d_left hc hverts hpos i₂ hi2R
        have hedge_eq : (rest[i₂]'(by omega), q) =
            ((mvEdgeAt d.vertices hpos ⟨i₂, by omega⟩).1,
             mvInterpolate (mvEdgeAt d.vertices hpos ⟨i₂, by omega⟩) t₂) := by
          rw [hedge_i2, hq2, mvPathEdges_getElem rest i₂ hi2R]
        rw [hedge_eq, mvInterior_sub_left ht2_0 ht2_1]
        have hsum_eq : i₁ + (i₂ - i₁) = i₂ := by omega
        constructor
        · rintro ⟨t, ht0, ht1, hp⟩
          refine ⟨t, ⟨ht0, by linarith, ?_⟩, Or.inl (by show i₁ < i₁ + (i₂ - i₁); omega),
            Or.inr ⟨Fin.ext (by dsimp; exact hsum_eq), ht1⟩⟩
          have hfin : (⟨i₁ + (i₂ - i₁), by omega⟩ : Fin d.vertices.length) = ⟨i₂, by omega⟩ := Fin.ext hsum_eq
          rw [hfin]; exact hp
        · rintro ⟨t, ⟨ht0, _, hp⟩, _, hlt2⟩
          have ht1 : t < t₂ := by
            rcases hlt2 with h | ⟨_, h⟩
            · exact absurd h (by show ¬ (i₁ + (i₂ - i₁) < i₂); omega)
            · exact h
          have hfin : (⟨i₁ + (i₂ - i₁), by omega⟩ : Fin d.vertices.length) = ⟨i₂, by omega⟩ := Fin.ext hsum_eq
          rw [hfin] at hp
          exact ⟨t, ht0, ht1, hp⟩
      · have hk1 : 1 ≤ k.val := by omega
        have hk2 : k.val < i₂ - i₁ := by omega
        have hk_eq : k = ⟨k.val, by omega⟩ := Fin.ext rfl
        rw [hk_eq, hpoly_edge_mid k.val hk1 hk2]
        have hedge_k : mvEdgeAt d.vertices hpos ⟨i₁ + k.val, by omega⟩ =
            (mvPathEdges rest)[i₁ + k.val]'(by rw [mvPathEdges_length]; omega) :=
          mvEdgeAt_d_left hc hverts hpos (i₁ + k.val) (by omega)
        rw [← hedge_k]
        constructor
        · rintro ⟨t, ht0, ht1, hp⟩
          exact ⟨t, ⟨ht0, ht1, hp⟩, Or.inl (by show i₁ < i₁ + k.val; omega),
            Or.inl (by show i₁ + k.val < i₂; omega)⟩
        · rintro ⟨t, ⟨ht0, ht1, hp⟩, _, _⟩
          exact ⟨t, ht0, ht1, hp⟩
  -- Rewrite RHS list sum as Finset sum over Fin poly.length × Fin (arc.length - 1)
  have hrhs_eq :
      ((mvClosedEdges poly).map fun ep =>
        ((mvPathEdges arc).map fun f => z2 (segsCross ep.1 ep.2 f.1 f.2)).sum).sum =
      ∑ kj ∈ (Finset.univ : Finset (Fin poly.length × Fin (arc.length - 1))),
        z2 (segsCross (mvEdgeAt poly hpoly_pos kj.1).1 (mvEdgeAt poly hpoly_pos kj.1).2
          ((mvPathEdges arc)[kj.2.val]'(by rw [mvPathEdges_length]; exact kj.2.isLt)).1
          ((mvPathEdges arc)[kj.2.val]'(by rw [mvPathEdges_length]; exact kj.2.isLt)).2) := by
    rw [mvClosedEdges_eq_map poly hpoly_pos]
    have hpe_arc : mvPathEdges arc = (List.finRange (arc.length - 1)).map
        (fun j : Fin (arc.length - 1) => (mvPathEdges arc)[j.val]'(by rw [mvPathEdges_length]; exact j.isLt)) := by
      apply List.ext_getElem
      · simp [mvPathEdges_length]
      · intro j hj1 hj2; simp
    conv_lhs => rw [hpe_arc]
    simp only [List.map_map, Function.comp_def]
    have hfin_sum : ∀ {n : ℕ} (g : Fin n → ZMod 2), ((List.finRange n).map g).sum = ∑ i : Fin n, g i := by
      intro n g
      have hv : (Finset.univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) := rfl
      rw [Finset.sum, hv, Multiset.map_coe, Multiset.sum_coe]
    rw [hfin_sum]
    simp_rw [hfin_sum]
    rw [← Fintype.sum_prod_type']
  rw [hrhs_eq]
  -- Filter both sums to the true terms and establish a bijection via Finset.sum_bij
  let S_L : Finset MVPlane :=
    ((mvCrossings d).filter (fun p => d.label p = some c1 ∧ ¬ mvDoublePoint (mvPathEdges rest) p)).filter
      (fun p => interlaces d p q)
  let S_R : Finset (Fin poly.length × Fin (arc.length - 1)) :=
    Finset.univ.filter (fun kj =>
      segsCross (mvEdgeAt poly hpoly_pos kj.1).1 (mvEdgeAt poly hpoly_pos kj.1).2
        ((mvPathEdges arc)[kj.2.val]'(by rw [mvPathEdges_length]; exact kj.2.isLt)).1
        ((mvPathEdges arc)[kj.2.val]'(by rw [mvPathEdges_length]; exact kj.2.isLt)).2)
  have hL_filter :
      (∑ p ∈ (mvCrossings d).filter (fun p => d.label p = some c1 ∧ ¬ mvDoublePoint (mvPathEdges rest) p),
        z2 (interlaces d p q)) = ∑ _p ∈ S_L, (1 : ZMod 2) := by
    unfold S_L z2
    exact (Finset.sum_filter _ _).symm
  have hR_filter :
      (∑ kj ∈ (Finset.univ : Finset (Fin poly.length × Fin (arc.length - 1))),
        z2 (segsCross (mvEdgeAt poly hpoly_pos kj.1).1 (mvEdgeAt poly hpoly_pos kj.1).2
          ((mvPathEdges arc)[kj.2.val]'(by rw [mvPathEdges_length]; exact kj.2.isLt)).1
          ((mvPathEdges arc)[kj.2.val]'(by rw [mvPathEdges_length]; exact kj.2.isLt)).2)) =
      ∑ _kj ∈ S_R, (1 : ZMod 2) := by
    unfold S_R z2
    exact (Finset.sum_filter _ _).symm
  rw [hL_filter, hR_filter]
  -- Bijection S_R -> S_L sending (k, j) to the unique intersection point of poly[k] and arc[j]
  symm
  refine Finset.sum_bij (fun kj hkj =>
    mvLineInter (mvEdgeAt d.vertices hpos ⟨i₁ + kj.1.val, by omega⟩)
      (mvEdgeAt d.vertices hpos ⟨rest.length - 1 + kj.2.val, by rw [hverts, mvJoin_length]; omega⟩))
    ?_ ?_ ?_ ?_
  · intro kj hkj
    simp only [S_R, Finset.mem_filter, Finset.mem_univ, true_and] at hkj
    rcases hkj with ⟨s, u, hs0, hs1, hu0, hu1, hsu⟩
    let p := mvInterpolate (mvEdgeAt poly hpoly_pos kj.1) s
    have hp_poly : mvInterior (mvEdgeAt poly hpoly_pos kj.1) p := ⟨s, hs0, hs1, rfl⟩
    obtain ⟨t, ht_pass, ht_gt, ht_lt⟩ := (hpoly_int_iff kj.1 p).mp hp_poly
    have hp_arc : isPassage d hpos p (⟨rest.length - 1 + kj.2.val, by rw [hverts, mvJoin_length]; omega⟩, u) := by
      refine ⟨hu0, hu1, ?_⟩
      rw [mvEdgeAt_d_right hc hverts hpos kj.2.val kj.2.isLt]; exact hsu.symm
    have hidx_ne : (⟨i₁ + kj.1.val, by omega⟩ : Fin d.vertices.length) ≠
        ⟨rest.length - 1 + kj.2.val, by rw [hverts, mvJoin_length]; omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hedge_ne : mvEdgeAt d.vertices hpos ⟨i₁ + kj.1.val, by omega⟩ ≠
        mvEdgeAt d.vertices hpos ⟨rest.length - 1 + kj.2.val, by rw [hverts, mvJoin_length]; omega⟩ :=
      fun h => hidx_ne (mvEdgeAt_inj d.vertices hpos hd.2.1 h)
    have hmem1 : mvEdgeAt d.vertices hpos ⟨i₁ + kj.1.val, by omega⟩ ∈ mvClosedEdges d.vertices := by
      rw [mvClosedEdges_eq_map d.vertices hpos]; exact List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩
    have hmem2 : mvEdgeAt d.vertices hpos ⟨rest.length - 1 + kj.2.val, by rw [hverts, mvJoin_length]; omega⟩ ∈ mvClosedEdges d.vertices := by
      rw [mvClosedEdges_eq_map d.vertices hpos]; exact List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩
    have hdet : mvDet (mvEdgeAt d.vertices hpos ⟨i₁ + kj.1.val, by omega⟩)
        (mvEdgeAt d.vertices hpos ⟨rest.length - 1 + kj.2.val, by rw [hverts, mvJoin_length]; omega⟩) ≠ 0 :=
      (hd.2.2.2.1 _ hmem1 _ hmem2 hedge_ne p ⟨t, ht_pass⟩ ⟨u, hp_arc⟩).1
    have hp_eq : mvLineInter (mvEdgeAt d.vertices hpos ⟨i₁ + kj.1.val, by omega⟩)
        (mvEdgeAt d.vertices hpos ⟨rest.length - 1 + kj.2.val, by rw [hverts, mvJoin_length]; omega⟩) = p := by
      rw [mvLineInter_eq hdet (ht_pass.2.2.trans hp_arc.2.2.symm), ht_pass.2.2]
    rw [hp_eq]
    have hp_dp : mvDoublePoint (mvClosedEdges d.vertices) p :=
      ⟨_, hmem1, _, hmem2, hedge_ne, ⟨t, ht_pass⟩, ⟨u, hp_arc⟩⟩
    have hp_lab : d.label p = some c1 := by
      obtain ⟨c, hc_lab⟩ := (hd.2.2.2.2 p).mpr hp_dp
      have htr : p ∈ mvTrace (mvPathEdges arc) :=
        ⟨(mvPathEdges arc)[kj.2.val]'(by rw [mvPathEdges_length]; exact kj.2.isLt),
         List.getElem_mem _, u, le_of_lt hu0, le_of_lt hu1, hsu.symm⟩
      rw [hc_lab, harc p htr c hc_lab]
    have hp_not_rest : ¬ mvDoublePoint (mvPathEdges rest) p := by
      rintro ⟨e1, he1, e2, he2, he12, ⟨t', ht'0, ht'1, ht'p⟩, ⟨u', hu'0, hu'1, hu'p⟩⟩
      obtain ⟨a₁, a₂, _, hiff⟩ := valid_doublePoint_passages hd hp_dp
      have hmem_r1 : ∃ (r1 : ℕ) (hr1 : r1 < rest.length - 1), e1 = mvEdgeAt d.vertices hpos ⟨r1, by omega⟩ := by
        obtain ⟨r1, hr1, rfl⟩ := List.getElem_of_mem he1
        rw [mvPathEdges_length] at hr1
        exact ⟨r1, hr1, (mvEdgeAt_d_left hc hverts hpos r1 hr1).symm⟩
      have hmem_r2 : ∃ (r2 : ℕ) (hr2 : r2 < rest.length - 1), e2 = mvEdgeAt d.vertices hpos ⟨r2, by omega⟩ := by
        obtain ⟨r2, hr2, rfl⟩ := List.getElem_of_mem he2
        rw [mvPathEdges_length] at hr2
        exact ⟨r2, hr2, (mvEdgeAt_d_left hc hverts hpos r2 hr2).symm⟩
      rcases hmem_r1 with ⟨r1, hr1, rfl⟩
      rcases hmem_r2 with ⟨r2, hr2, rfl⟩
      have h1 := (hiff (⟨r1, by omega⟩, t')).mp ⟨ht'0, ht'1, ht'p⟩
      have h2 := (hiff (⟨r2, by omega⟩, u')).mp ⟨hu'0, hu'1, hu'p⟩
      have h3 := (hiff (⟨rest.length - 1 + kj.2.val, by rw [hverts, mvJoin_length]; omega⟩, u)).mp hp_arc
      have hr12 : r1 ≠ r2 := fun h => he12 (by congr 1; exact Fin.ext h)
      rcases h3 with h3 | h3
      · rcases h1 with h1 | h1
        · have := congrArg (fun x => x.1.val) (h1.trans h3.symm); dsimp at this; omega
        · rcases h2 with h2 | h2
          · have := congrArg (fun x => x.1.val) (h2.trans h3.symm); dsimp at this; omega
          · exact hr12 (congrArg (fun x => x.1.val) (h1.trans h2.symm))
      · rcases h1 with h1 | h1
        · rcases h2 with h2 | h2
          · exact hr12 (congrArg (fun x => x.1.val) (h1.trans h2.symm))
          · have := congrArg (fun x => x.1.val) (h2.trans h3.symm); dsimp at this; omega
        · have := congrArg (fun x => x.1.val) (h1.trans h3.symm); dsimp at this; omega
    have hp_inter : interlaces d p q := by
      refine ⟨hpos, (⟨i₁ + kj.1.val, by omega⟩, t),
        (⟨rest.length - 1 + kj.2.val, by rw [hverts, mvJoin_length]; omega⟩, u),
        b₁, b₂, ht_pass, hp_arc, hb1_pass, hb2_pass,
        Or.inl (by show i₁ + kj.1.val < rest.length - 1 + kj.2.val; omega), hb12,
        Or.inr ⟨ht_gt, ht_lt, Or.inl (by show i₂ < rest.length - 1 + kj.2.val; omega)⟩⟩
    simp only [S_L, Finset.mem_filter, mem_mvCrossings_iff hd]
    exact ⟨⟨hp_dp, hp_lab, hp_not_rest⟩, hp_inter⟩
  · -- Injectivity on S_R
    intro kj₁ hkj₁ kj₂ hkj₂ heq
    simp only [S_R, Finset.mem_filter, Finset.mem_univ, true_and] at hkj₁ hkj₂
    rcases hkj₁ with ⟨s₁, u₁, hs1_0, hs1_1, hu1_0, hu1_1, hsu₁⟩
    rcases hkj₂ with ⟨s₂, u₂, hs2_0, hs2_1, hu2_0, hu2_1, hsu₂⟩
    let p₁ := mvInterpolate (mvEdgeAt poly hpoly_pos kj₁.1) s₁
    let p₂ := mvInterpolate (mvEdgeAt poly hpoly_pos kj₂.1) s₂
    obtain ⟨t₁', ht1'_pass, _, _⟩ := (hpoly_int_iff kj₁.1 p₁).mp ⟨s₁, hs1_0, hs1_1, rfl⟩
    obtain ⟨t₂', ht2'_pass, _, _⟩ := (hpoly_int_iff kj₂.1 p₂).mp ⟨s₂, hs2_0, hs2_1, rfl⟩
    have hp1_arc : isPassage d hpos p₁ (⟨rest.length - 1 + kj₁.2.val, by rw [hverts, mvJoin_length]; omega⟩, u₁) := by
      refine ⟨hu1_0, hu1_1, ?_⟩
      rw [mvEdgeAt_d_right hc hverts hpos kj₁.2.val kj₁.2.isLt]; exact hsu₁.symm
    have hp2_arc : isPassage d hpos p₂ (⟨rest.length - 1 + kj₂.2.val, by rw [hverts, mvJoin_length]; omega⟩, u₂) := by
      refine ⟨hu2_0, hu2_1, ?_⟩
      rw [mvEdgeAt_d_right hc hverts hpos kj₂.2.val kj₂.2.isLt]; exact hsu₂.symm
    have hdet1 : mvDet (mvEdgeAt d.vertices hpos ⟨i₁ + kj₁.1.val, by omega⟩)
        (mvEdgeAt d.vertices hpos ⟨rest.length - 1 + kj₁.2.val, by rw [hverts, mvJoin_length]; omega⟩) ≠ 0 := by
      have hm1 : mvEdgeAt d.vertices hpos ⟨i₁ + kj₁.1.val, by omega⟩ ∈ mvClosedEdges d.vertices := by
        rw [mvClosedEdges_eq_map d.vertices hpos]; exact List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩
      have hm2 : mvEdgeAt d.vertices hpos ⟨rest.length - 1 + kj₁.2.val, by rw [hverts, mvJoin_length]; omega⟩ ∈ mvClosedEdges d.vertices := by
        rw [mvClosedEdges_eq_map d.vertices hpos]; exact List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩
      have hne : mvEdgeAt d.vertices hpos ⟨i₁ + kj₁.1.val, by omega⟩ ≠
          mvEdgeAt d.vertices hpos ⟨rest.length - 1 + kj₁.2.val, by rw [hverts, mvJoin_length]; omega⟩ :=
        fun h => by have := congrArg Fin.val (mvEdgeAt_inj d.vertices hpos hd.2.1 h); dsimp at this; omega
      exact (hd.2.2.2.1 _ hm1 _ hm2 hne p₁ ⟨t₁', ht1'_pass⟩ ⟨u₁, hp1_arc⟩).1
    have hdet2 : mvDet (mvEdgeAt d.vertices hpos ⟨i₁ + kj₂.1.val, by omega⟩)
        (mvEdgeAt d.vertices hpos ⟨rest.length - 1 + kj₂.2.val, by rw [hverts, mvJoin_length]; omega⟩) ≠ 0 := by
      have hm1 : mvEdgeAt d.vertices hpos ⟨i₁ + kj₂.1.val, by omega⟩ ∈ mvClosedEdges d.vertices := by
        rw [mvClosedEdges_eq_map d.vertices hpos]; exact List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩
      have hm2 : mvEdgeAt d.vertices hpos ⟨rest.length - 1 + kj₂.2.val, by rw [hverts, mvJoin_length]; omega⟩ ∈ mvClosedEdges d.vertices := by
        rw [mvClosedEdges_eq_map d.vertices hpos]; exact List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩
      have hne : mvEdgeAt d.vertices hpos ⟨i₁ + kj₂.1.val, by omega⟩ ≠
          mvEdgeAt d.vertices hpos ⟨rest.length - 1 + kj₂.2.val, by rw [hverts, mvJoin_length]; omega⟩ :=
        fun h => by have := congrArg Fin.val (mvEdgeAt_inj d.vertices hpos hd.2.1 h); dsimp at this; omega
      exact (hd.2.2.2.1 _ hm1 _ hm2 hne p₂ ⟨t₂', ht2'_pass⟩ ⟨u₂, hp2_arc⟩).1
    rw [mvLineInter_eq hdet1 (ht1'_pass.2.2.trans hp1_arc.2.2.symm), ht1'_pass.2.2,
        mvLineInter_eq hdet2 (ht2'_pass.2.2.trans hp2_arc.2.2.symm), ht2'_pass.2.2] at heq
    have hp1_dp : mvDoublePoint (mvClosedEdges d.vertices) p₁ := by
      have hm1 : mvEdgeAt d.vertices hpos ⟨i₁ + kj₁.1.val, by omega⟩ ∈ mvClosedEdges d.vertices := by
        rw [mvClosedEdges_eq_map d.vertices hpos]; exact List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩
      have hm2 : mvEdgeAt d.vertices hpos ⟨rest.length - 1 + kj₁.2.val, by rw [hverts, mvJoin_length]; omega⟩ ∈ mvClosedEdges d.vertices := by
        rw [mvClosedEdges_eq_map d.vertices hpos]; exact List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩
      have hne : mvEdgeAt d.vertices hpos ⟨i₁ + kj₁.1.val, by omega⟩ ≠
          mvEdgeAt d.vertices hpos ⟨rest.length - 1 + kj₁.2.val, by rw [hverts, mvJoin_length]; omega⟩ :=
        fun h => by have := congrArg Fin.val (mvEdgeAt_inj d.vertices hpos hd.2.1 h); dsimp at this; omega
      exact ⟨_, hm1, _, hm2, hne, ⟨t₁', ht1'_pass⟩, ⟨u₁, hp1_arc⟩⟩
    obtain ⟨a₁, a₂, ha12, hiff⟩ := valid_doublePoint_passages hd hp1_dp
    have h1a := (hiff _).mp ht1'_pass
    have h1b := (hiff _).mp hp1_arc
    rw [← heq] at ht2'_pass hp2_arc
    have h2a := (hiff _).mp ht2'_pass
    have h2b := (hiff _).mp hp2_arc
    have ha1_eq : a₁ = (⟨i₁ + kj₁.1.val, by omega⟩, t₁') ∧
        a₂ = (⟨rest.length - 1 + kj₁.2.val, by rw [hverts, mvJoin_length]; omega⟩, u₁) := by
      rcases h1a with h1a | h1a <;> rcases h1b with h1b | h1b
      · have := congrArg (fun x => x.1.val) (h1a.trans h1b.symm); dsimp at this; omega
      · exact ⟨h1a.symm, h1b.symm⟩
      · have hlt : passLt a₂ a₁ := by rw [← h1a, ← h1b]; left; show i₁ + kj₁.1.val < rest.length - 1 + kj₁.2.val; omega
        exact absurd ha12 (passLt_asymm hlt)
      · have := congrArg (fun x => x.1.val) (h1a.trans h1b.symm); dsimp at this; omega
    have ha2_eq : a₁ = (⟨i₁ + kj₂.1.val, by omega⟩, t₂') ∧
        a₂ = (⟨rest.length - 1 + kj₂.2.val, by rw [hverts, mvJoin_length]; omega⟩, u₂) := by
      rcases h2a with h2a | h2a <;> rcases h2b with h2b | h2b
      · have := congrArg (fun x => x.1.val) (h2a.trans h2b.symm); dsimp at this; omega
      · exact ⟨h2a.symm, h2b.symm⟩
      · have hlt : passLt a₂ a₁ := by rw [← h2a, ← h2b]; left; show i₁ + kj₂.1.val < rest.length - 1 + kj₂.2.val; omega
        exact absurd ha12 (passLt_asymm hlt)
      · have := congrArg (fun x => x.1.val) (h2a.trans h2b.symm); dsimp at this; omega
    have hk_eq : kj₁.1.val = kj₂.1.val := by
      have := congrArg (fun x => x.1.val) (ha1_eq.1.symm.trans ha2_eq.1); dsimp at this; omega
    have hj_eq : kj₁.2.val = kj₂.2.val := by
      have := congrArg (fun x => x.1.val) (ha1_eq.2.symm.trans ha2_eq.2); dsimp at this; omega
    exact Prod.ext (Fin.ext hk_eq) (Fin.ext hj_eq)
  · -- Surjectivity onto S_L
    intro p hp
    simp only [S_L, Finset.mem_filter, mem_mvCrossings_iff hd] at hp
    rcases hp with ⟨⟨hp_dp, hp_lab, hp_not_rest⟩, hp_inter⟩
    rcases hp_inter with ⟨hpos', a₁, a₂, b₁', b₂', ha1, ha2, hb1', hb2', ha12, hb12', hor⟩
    have hb_eq : b₁' = b₁ ∧ b₂' = b₂ := by
      have h1 := (hq_pass_iff b₁').mp hb1'
      have h2 := (hq_pass_iff b₂').mp hb2'
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd hb12' (passLt_asymm hb12')
      · exact ⟨rfl, rfl⟩
      · exact absurd hb12' (passLt_asymm hb12)
      · exact absurd hb12' (passLt_asymm hb12')
    rcases hb_eq with ⟨rfl, rfl⟩
    -- One of a₁, a₂ is strictly between b₁ and b₂ (so in rest, index in [i₁, i₂]),
    -- and the other cannot also be in rest (since ¬ mvDoublePoint (mvPathEdges rest) p), so it's in arc!
    have ha2_ge : rest.length - 1 ≤ a₂.1.val := by
      by_contra hlt
      apply hp_not_rest
      have ha1_lt : a₁.1.val < rest.length - 1 := by
        rcases ha12 with h | ⟨h, _⟩
        · have : a₁.1.val < a₂.1.val := h; omega
        · rw [h]; omega
      have h1 := mvEdgeAt_d_left hc hverts hpos a₁.1.val ha1_lt
      have h2 := mvEdgeAt_d_left hc hverts hpos a₂.1.val (by omega)
      have hne_idx : a₁.1 ≠ a₂.1 := by
        intro heq_i
        have ht_eq : a₁.2 = a₂.2 := by
          have := ha1.2.2.trans ha2.2.2.symm
          rw [heq_i] at this
          exact mvInterpolate_inj (mvEdgeAt_ne d.vertices hd.1 hd.2.1 a₂.1) this
        exact passLt_asymm ha12 (Prod.ext heq_i ht_eq ▸ ha12)
      have hne_e : (mvPathEdges rest)[a₁.1.val]'(by rw [mvPathEdges_length]; exact ha1_lt) ≠
          (mvPathEdges rest)[a₂.1.val]'(by rw [mvPathEdges_length]; omega) := by
        intro h
        apply hne_idx
        apply mvEdgeAt_inj d.vertices hpos hd.2.1
        rw [h1, h2, h]
      refine ⟨_, List.getElem_mem _, _, List.getElem_mem _, hne_e, ?_, ?_⟩
      · refine ⟨a₁.2, ha1.1, ha1.2.1, ?_⟩
        rw [← h1]; exact ha1.2.2
      · refine ⟨a₂.2, ha2.1, ha2.2.1, ?_⟩
        rw [← h2]; exact ha2.2.2
    -- Since a₂.1 ≥ R > i₂ = b₂.1, we must be in the second branch: b₁ < a₁ < b₂ < a₂
    have ha1_between : passLt b₁ a₁ ∧ passLt a₁ b₂ := by
      rcases hor with ⟨_, _, ha2_lt⟩ | ⟨h1, h2, _⟩
      · exfalso
        have : a₂.1.val ≤ i₂ := by
          rcases ha2_lt with h | ⟨h, _⟩
          · exact le_of_lt h
          · exact le_of_eq (congrArg Fin.val h)
        omega
      · exact ⟨h1, h2⟩
    have ha1_lo : i₁ ≤ a₁.1.val := by
      rcases ha1_between.1 with h | ⟨h, _⟩
      · exact le_of_lt h
      · exact le_of_eq (congrArg Fin.val h)
    have ha1_hi : a₁.1.val ≤ i₂ := by
      rcases ha1_between.2 with h | ⟨h, _⟩
      · exact le_of_lt h
      · exact le_of_eq (congrArg Fin.val h)
    let k : Fin poly.length := ⟨a₁.1.val - i₁, by omega⟩
    have hlen_d : d.vertices.length = (rest.length - 1) + (arc.length - 1) := by rw [hverts, mvJoin_length]
    let j : Fin (arc.length - 1) := ⟨a₂.1.val - (rest.length - 1), by have := a₂.1.isLt; omega⟩
    have hk_idx : (⟨i₁ + k.val, by omega⟩ : Fin d.vertices.length) = a₁.1 := Fin.ext (by dsimp [k]; omega)
    have hj_idx : (⟨rest.length - 1 + j.val, by rw [hverts, mvJoin_length]; omega⟩ : Fin d.vertices.length) = a₂.1 :=
      Fin.ext (by dsimp [j]; omega)
    have hp_poly : mvInterior (mvEdgeAt poly hpoly_pos k) p := by
      rw [hpoly_int_iff k p]
      refine ⟨a₁.2, ?_, ?_, ?_⟩
      · rw [hk_idx]; exact ha1
      · rw [hk_idx]; exact ha1_between.1
      · rw [hk_idx]; exact ha1_between.2
    rcases hp_poly with ⟨s, hs0, hs1, hsp⟩
    have hp_arc_e : mvInterpolate ((mvPathEdges arc)[j.val]'(by rw [mvPathEdges_length]; exact j.isLt)) a₂.2 = p := by
      have h2 := mvEdgeAt_d_right hc hverts hpos j.val j.isLt
      rw [← h2, hj_idx]; exact ha2.2.2
    refine ⟨(k, j), ?_, ?_⟩
    · simp only [S_R, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨s, a₂.2, hs0, hs1, ha2.1, ha2.2.1, hsp.trans hp_arc_e.symm⟩
    · rw [hk_idx, hj_idx]
      have hm1 : mvEdgeAt d.vertices hpos a₁.1 ∈ mvClosedEdges d.vertices := by
        rw [mvClosedEdges_eq_map d.vertices hpos]; exact List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩
      have hm2 : mvEdgeAt d.vertices hpos a₂.1 ∈ mvClosedEdges d.vertices := by
        rw [mvClosedEdges_eq_map d.vertices hpos]; exact List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩
      have hne : mvEdgeAt d.vertices hpos a₁.1 ≠ mvEdgeAt d.vertices hpos a₂.1 :=
        fun h => by have := congrArg Fin.val (mvEdgeAt_inj d.vertices hpos hd.2.1 h); omega
      have hdet : mvDet (mvEdgeAt d.vertices hpos a₁.1) (mvEdgeAt d.vertices hpos a₂.1) ≠ 0 :=
        (hd.2.2.2.1 _ hm1 _ hm2 hne p ⟨a₁.2, ha1⟩ ⟨a₂.2, ha2⟩).1
      rw [mvLineInter_eq hdet (ha1.2.2.trans ha2.2.2.symm), ha1.2.2]
  · intro _ _; rfl

private lemma mvJoin_getElem_left {x : MVDiagram} {rest arc : List MVPlane}
    (hvx : x.vertices = mvJoin rest arc) (i : ℕ) (hi : i < rest.length - 1)
    (hi' : i < x.vertices.length) :
    x.vertices[i]'hi' = rest[i]'(by omega) := by
  rcases x with ⟨xvs, xlab⟩; dsimp only at hvx hi' ⊢; subst hvx
  change (rest.dropLast ++ arc.dropLast)[i]'(by simp; omega) = rest[i]'(by omega)
  rw [List.getElem_append_left (by simp; omega), List.getElem_dropLast]

private lemma mvJoin_getElem_right {x : MVDiagram} {rest arc : List MVPlane}
    (hvx : x.vertices = mvJoin rest arc) (j : ℕ) (hj : j < arc.length - 1)
    (hj' : rest.length - 1 + j < x.vertices.length) :
    x.vertices[rest.length - 1 + j]'hj' = arc[j]'(by omega) := by
  rcases x with ⟨xvs, xlab⟩; dsimp only at hvx hj' ⊢; subst hvx
  have hlen : rest.length - 1 + j < (rest.dropLast ++ arc.dropLast).length := by simp; omega
  change (rest.dropLast ++ arc.dropLast)[rest.length - 1 + j]'hlen = arc[j]'(by omega)
  rw [List.getElem_append_right (by simp)]
  simp only [List.length_dropLast, List.getElem_dropLast]
  congr 1; omega

/-- Helper: for any color c ≠ detour color, the crossings of color c and their passages in rest
are identical between d and e. -/
private lemma mvDetour_ne_color_crossings {d e : MVDiagram} {rest oldArc newArc : List MVPlane}
    {color c : MVType} (hd : d.Valid) (he : e.Valid)
    (hc1 : mvCuts rest oldArc) (hc2 : mvCuts rest newArc)
    (hv1 : d.vertices = mvJoin rest oldArc) (hv2 : e.vertices = mvJoin rest newArc)
    (ha1 : mvArcHasType d oldArc color) (ha2 : mvArcHasType e newArc color)
    (hrest_lab : ∀ p, mvDoublePoint (mvPathEdges rest) p → d.label p = e.label p)
    (hne : c ≠ color) :
    (mvCrossings d).filter (fun p => d.label p = some c) =
      (mvCrossings e).filter (fun p => e.label p = some c) := by
  ext p
  simp only [Finset.mem_filter, mem_mvCrossings_iff hd, mem_mvCrossings_iff he]
  have hce1 : mvClosedEdges d.vertices = mvPathEdges rest ++ mvPathEdges oldArc := by
    rw [hv1]; exact mvClosedEdges_mvJoin hc1
  have hce2 : mvClosedEdges e.vertices = mvPathEdges rest ++ mvPathEdges newArc := by
    rw [hv2]; exact mvClosedEdges_mvJoin hc2
  have hdp_rest : ∀ (x : MVDiagram) (arc : List MVPlane) (hx : x.Valid) (hcx : mvCuts rest arc)
      (hvx : x.vertices = mvJoin rest arc) (hax : mvArcHasType x arc color),
      mvDoublePoint (mvClosedEdges x.vertices) p → x.label p = some c →
        mvDoublePoint (mvPathEdges rest) p := by
    intro x arc hx hcx hvx hax hdp hlab
    have hxpos : 0 < x.vertices.length := by have := hx.1; omega
    obtain ⟨a₁, a₂, ha12, hiff⟩ := valid_doublePoint_passages hx hdp
    have ha1_lt := mvPassage_in_rest_of_ne_color hx hcx hvx hax hne hlab ((hiff a₁).mpr (Or.inl rfl))
    have ha2_lt := mvPassage_in_rest_of_ne_color hx hcx hvx hax hne hlab ((hiff a₂).mpr (Or.inr rfl))
    have h1 := mvEdgeAt_d_left hcx hvx hxpos a₁.1.val ha1_lt
    have h2 := mvEdgeAt_d_left hcx hvx hxpos a₂.1.val ha2_lt
    have ha1_p := (hiff a₁).mpr (Or.inl rfl)
    have ha2_p := (hiff a₂).mpr (Or.inr rfl)
    have hne_i : a₁.1 ≠ a₂.1 := by
      intro heqi
      have ht : a₁.2 = a₂.2 := by
        have := ha1_p.2.2.trans ha2_p.2.2.symm
        rw [heqi] at this
        exact mvInterpolate_inj (mvEdgeAt_ne x.vertices hx.1 hx.2.1 a₂.1) this
      exact passLt_asymm ha12 (Prod.ext heqi ht ▸ ha12)
    have hne_e : (mvPathEdges rest)[a₁.1.val]'(by rw [mvPathEdges_length]; exact ha1_lt) ≠
        (mvPathEdges rest)[a₂.1.val]'(by rw [mvPathEdges_length]; exact ha2_lt) := by
      intro h; apply hne_i; apply mvEdgeAt_inj x.vertices hxpos hx.2.1; rw [h1, h2, h]
    refine ⟨_, List.getElem_mem _, _, List.getElem_mem _, hne_e,
      ⟨a₁.2, ha1_p.1, ha1_p.2.1, by rw [← h1]; exact ha1_p.2.2⟩,
      ⟨a₂.2, ha2_p.1, ha2_p.2.1, by rw [← h2]; exact ha2_p.2.2⟩⟩
  constructor
  · rintro ⟨hdp, hlab⟩
    have hrr := hdp_rest d oldArc hd hc1 hv1 ha1 hdp hlab
    refine ⟨?_, by rw [← hrest_lab p hrr]; exact hlab⟩
    rcases hrr with ⟨e1, he1, e2, he2, hne_e, hi1, hi2⟩
    exact ⟨e1, by rw [hce2]; exact List.mem_append_left _ he1,
           e2, by rw [hce2]; exact List.mem_append_left _ he2, hne_e, hi1, hi2⟩
  · rintro ⟨hdp, hlab⟩
    have hrr := hdp_rest e newArc he hc2 hv2 ha2 hdp hlab
    refine ⟨?_, by rw [hrest_lab p hrr]; exact hlab⟩
    rcases hrr with ⟨e1, he1, e2, he2, hne_e, hi1, hi2⟩
    exact ⟨e1, by rw [hce1]; exact List.mem_append_left _ he1,
           e2, by rw [hce1]; exact List.mem_append_left _ he2, hne_e, hi1, hi2⟩

private lemma mvDetour_rest_interlaces_iff {d e : MVDiagram} {rest oldArc newArc : List MVPlane}
    (hd : d.Valid) (he : e.Valid)
    (hc1 : mvCuts rest oldArc) (hc2 : mvCuts rest newArc)
    (hv1 : d.vertices = mvJoin rest oldArc) (hv2 : e.vertices = mvJoin rest newArc)
    {p q : MVPlane} (hp : mvDoublePoint (mvPathEdges rest) p) (hq : mvDoublePoint (mvPathEdges rest) q) :
    interlaces d p q ↔ interlaces e p q := by
  have hpos1 : 0 < d.vertices.length := by have := hd.1; omega
  have hpos2 : 0 < e.vertices.length := by have := he.1; omega
  have hR1 : rest.length - 1 ≤ d.vertices.length := by rw [hv1, mvJoin_length]; omega
  have hR2 : rest.length - 1 ≤ e.vertices.length := by rw [hv2, mvJoin_length]; omega
  have hpass_rest : ∀ (x : MVDiagram) (arc : List MVPlane) (hx : x.Valid) (hcx : mvCuts rest arc)
      (hvx : x.vertices = mvJoin rest arc) (hxpos : 0 < x.vertices.length)
      {r : MVPlane} (hr : mvDoublePoint (mvPathEdges rest) r) (a : Fin x.vertices.length × ℝ),
      isPassage x hxpos r a →
        ∃ hlt : a.1.val < rest.length - 1,
          mvInterpolate ((mvPathEdges rest)[a.1.val]'(by rw [mvPathEdges_length]; exact hlt)) a.2 = r := by
    intro x arc hx hcx hvx hxpos r hr a ha
    have hce : mvClosedEdges x.vertices = mvPathEdges rest ++ mvPathEdges arc := by
      rw [hvx]; exact mvClosedEdges_mvJoin hcx
    have hr_dp : mvDoublePoint (mvClosedEdges x.vertices) r := by
      rcases hr with ⟨e1, he1, e2, he2, hne, hi1, hi2⟩
      exact ⟨e1, by rw [hce]; exact List.mem_append_left _ he1,
             e2, by rw [hce]; exact List.mem_append_left _ he2, hne, hi1, hi2⟩
    obtain ⟨a₁, a₂, _, hiff⟩ := valid_doublePoint_passages hx hr_dp
    rcases hr with ⟨e1, he1, e2, he2, hne_e, ⟨t1, ht1_0, ht1_1, ht1⟩, ⟨t2, ht2_0, ht2_1, ht2⟩⟩
    obtain ⟨r1, hr1, rfl⟩ := List.getElem_of_mem he1
    obtain ⟨r2, hr2, rfl⟩ := List.getElem_of_mem he2
    rw [mvPathEdges_length] at hr1 hr2
    have hR : rest.length - 1 ≤ x.vertices.length := by rw [hvx, mvJoin_length]; omega
    have hp1 : isPassage x hxpos r (⟨r1, by omega⟩, t1) :=
      ⟨ht1_0, ht1_1, by rw [mvEdgeAt_d_left hcx hvx hxpos r1 hr1]; exact ht1⟩
    have hp2 : isPassage x hxpos r (⟨r2, by omega⟩, t2) :=
      ⟨ht2_0, ht2_1, by rw [mvEdgeAt_d_left hcx hvx hxpos r2 hr2]; exact ht2⟩
    have hr12 : r1 ≠ r2 := fun h => hne_e (by congr 1)
    have h1 := (hiff _).mp hp1
    have h2 := (hiff _).mp hp2
    have ha' := (hiff a).mp ha
    have ha_lt : a.1.val < rest.length - 1 := by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exfalso; exact hr12 (congrArg (fun z => z.1.val) (h1.trans h2.symm))
      · rcases ha' with rfl | rfl
        · rw [← h1]; exact hr1
        · rw [← h2]; exact hr2
      · rcases ha' with rfl | rfl
        · rw [← h2]; exact hr2
        · rw [← h1]; exact hr1
      · exfalso; exact hr12 (congrArg (fun z => z.1.val) (h1.trans h2.symm))
    refine ⟨ha_lt, ?_⟩
    have := mvEdgeAt_d_left hcx hvx hxpos a.1.val ha_lt
    rw [← this]; exact ha.2.2
  constructor
  · rintro ⟨_, a₁, a₂, b₁, b₂, ha1, ha2, hb1, hb2, ha12, hb12, hor⟩
    have ⟨ha1_lt, ha1_r⟩ := hpass_rest d oldArc hd hc1 hv1 hpos1 hp a₁ ha1
    have ⟨ha2_lt, ha2_r⟩ := hpass_rest d oldArc hd hc1 hv1 hpos1 hp a₂ ha2
    have ⟨hb1_lt, hb1_r⟩ := hpass_rest d oldArc hd hc1 hv1 hpos1 hq b₁ hb1
    have ⟨hb2_lt, hb2_r⟩ := hpass_rest d oldArc hd hc1 hv1 hpos1 hq b₂ hb2
    let lift : ∀ x : Fin d.vertices.length × ℝ, x.1.val < rest.length - 1 → Fin e.vertices.length × ℝ :=
      fun x hx => (⟨x.1.val, by omega⟩, x.2)
    have hlift_lt : ∀ {x y} (hx hy), passLt x y → passLt (lift x hx) (lift y hy) := by
      intro x y hx hy h
      rcases h with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨Fin.ext (by dsimp [lift]; exact congrArg Fin.val h1), h2⟩
    refine ⟨hpos2, lift a₁ ha1_lt, lift a₂ ha2_lt, lift b₁ hb1_lt, lift b₂ hb2_lt,
      ⟨ha1.1, ha1.2.1, by rw [mvEdgeAt_d_left hc2 hv2 hpos2 a₁.1.val ha1_lt]; exact ha1_r⟩,
      ⟨ha2.1, ha2.2.1, by rw [mvEdgeAt_d_left hc2 hv2 hpos2 a₂.1.val ha2_lt]; exact ha2_r⟩,
      ⟨hb1.1, hb1.2.1, by rw [mvEdgeAt_d_left hc2 hv2 hpos2 b₁.1.val hb1_lt]; exact hb1_r⟩,
      ⟨hb2.1, hb2.2.1, by rw [mvEdgeAt_d_left hc2 hv2 hpos2 b₂.1.val hb2_lt]; exact hb2_r⟩,
      hlift_lt ha1_lt ha2_lt ha12, hlift_lt hb1_lt hb2_lt hb12, ?_⟩
    rcases hor with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨hlift_lt ha1_lt hb1_lt h1, hlift_lt hb1_lt ha2_lt h2, hlift_lt ha2_lt hb2_lt h3⟩
    · exact Or.inr ⟨hlift_lt hb1_lt ha1_lt h1, hlift_lt ha1_lt hb2_lt h2, hlift_lt hb2_lt ha2_lt h3⟩
  · rintro ⟨_, a₁, a₂, b₁, b₂, ha1, ha2, hb1, hb2, ha12, hb12, hor⟩
    have ⟨ha1_lt, ha1_r⟩ := hpass_rest e newArc he hc2 hv2 hpos2 hp a₁ ha1
    have ⟨ha2_lt, ha2_r⟩ := hpass_rest e newArc he hc2 hv2 hpos2 hp a₂ ha2
    have ⟨hb1_lt, hb1_r⟩ := hpass_rest e newArc he hc2 hv2 hpos2 hq b₁ hb1
    have ⟨hb2_lt, hb2_r⟩ := hpass_rest e newArc he hc2 hv2 hpos2 hq b₂ hb2
    let lift : ∀ x : Fin e.vertices.length × ℝ, x.1.val < rest.length - 1 → Fin d.vertices.length × ℝ :=
      fun x hx => (⟨x.1.val, by omega⟩, x.2)
    have hlift_lt : ∀ {x y} (hx hy), passLt x y → passLt (lift x hx) (lift y hy) := by
      intro x y hx hy h
      rcases h with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨Fin.ext (by dsimp [lift]; exact congrArg Fin.val h1), h2⟩
    refine ⟨hpos1, lift a₁ ha1_lt, lift a₂ ha2_lt, lift b₁ hb1_lt, lift b₂ hb2_lt,
      ⟨ha1.1, ha1.2.1, by rw [mvEdgeAt_d_left hc1 hv1 hpos1 a₁.1.val ha1_lt]; exact ha1_r⟩,
      ⟨ha2.1, ha2.2.1, by rw [mvEdgeAt_d_left hc1 hv1 hpos1 a₂.1.val ha2_lt]; exact ha2_r⟩,
      ⟨hb1.1, hb1.2.1, by rw [mvEdgeAt_d_left hc1 hv1 hpos1 b₁.1.val hb1_lt]; exact hb1_r⟩,
      ⟨hb2.1, hb2.2.1, by rw [mvEdgeAt_d_left hc1 hv1 hpos1 b₂.1.val hb2_lt]; exact hb2_r⟩,
      hlift_lt ha1_lt ha2_lt ha12, hlift_lt hb1_lt hb2_lt hb12, ?_⟩
    rcases hor with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨hlift_lt ha1_lt hb1_lt h1, hlift_lt hb1_lt ha2_lt h2, hlift_lt ha2_lt hb2_lt h3⟩
    · exact Or.inr ⟨hlift_lt hb1_lt ha1_lt h1, hlift_lt ha1_lt hb2_lt h2, hlift_lt hb2_lt ha2_lt h3⟩

/-- Core detour invariance when the detour color is c1 ≠ c2. -/
private lemma mvDetour_sum_eq_color {d e : MVDiagram} {rest oldArc newArc : List MVPlane}
    {c1 c2 : MVType} (hd : d.Valid) (he : e.Valid)
    (hc1 : mvCuts rest oldArc) (hc2 : mvCuts rest newArc)
    (hv1 : d.vertices = mvJoin rest oldArc) (hv2 : e.vertices = mvJoin rest newArc)
    (ha1 : mvArcHasType d oldArc c1) (ha2 : mvArcHasType e newArc c1)
    (hrest_lab : ∀ p, mvDoublePoint (mvPathEdges rest) p → d.label p = e.label p)
    (hc12 : c1 ≠ c2) :
    (∑ q ∈ (mvCrossings d).filter (fun q => d.label q = some c2),
      ∑ p ∈ (mvCrossings d).filter (fun p => d.label p = some c1), z2 (interlaces d p q)) =
    (∑ q ∈ (mvCrossings e).filter (fun q => e.label q = some c2),
      ∑ p ∈ (mvCrossings e).filter (fun p => e.label p = some c1), z2 (interlaces e p q)) := by
  have hQ_eq := mvDetour_ne_color_crossings hd he hc1 hc2 hv1 hv2 ha1 ha2 hrest_lab hc12.symm
  rw [← hQ_eq]
  refine Finset.sum_congr rfl fun q hq => ?_
  simp only [Finset.mem_filter, mem_mvCrossings_iff hd] at hq
  rcases hq with ⟨hq_dp_d, hq_lab_d⟩
  have hdpos : 0 < d.vertices.length := by have := hd.1; omega
  have hepos : 0 < e.vertices.length := by have := he.1; omega
  obtain ⟨b₁, b₂, hb12, hb_iff⟩ := valid_doublePoint_passages hd hq_dp_d
  have hb1_p := (hb_iff b₁).mpr (Or.inl rfl)
  have hb2_p := (hb_iff b₂).mpr (Or.inr rfl)
  have hb1_lt := mvPassage_in_rest_of_ne_color hd hc1 hv1 ha1 hc12.symm hq_lab_d hb1_p
  have hb2_lt := mvPassage_in_rest_of_ne_color hd hc1 hv1 ha1 hc12.symm hq_lab_d hb2_p
  have hi12 : b₁.1.val < b₂.1.val := by
    rcases hb12 with h | ⟨h1, h2⟩
    · exact h
    · exfalso
      have := hb1_p.2.2.trans hb2_p.2.2.symm
      rw [h1] at this
      have ht := mvInterpolate_inj (mvEdgeAt_ne d.vertices hd.1 hd.2.1 b₂.1) this
      linarith
  have hq1 : mvInterpolate ((mvPathEdges rest)[b₁.1.val]'(by rw [mvPathEdges_length]; exact hb1_lt)) b₁.2 = q := by
    rw [← mvEdgeAt_d_left hc1 hv1 hdpos b₁.1.val hb1_lt]; exact hb1_p.2.2
  have hq2 : mvInterpolate ((mvPathEdges rest)[b₂.1.val]'(by rw [mvPathEdges_length]; exact hb2_lt)) b₂.2 = q := by
    rw [← mvEdgeAt_d_left hc1 hv1 hdpos b₂.1.val hb2_lt]; exact hb2_p.2.2
  have hq_rest : mvDoublePoint (mvPathEdges rest) q := by
    have hne_e : (mvPathEdges rest)[b₁.1.val]'(by rw [mvPathEdges_length]; exact hb1_lt) ≠
        (mvPathEdges rest)[b₂.1.val]'(by rw [mvPathEdges_length]; exact hb2_lt) := by
      intro h
      have h1 := mvEdgeAt_d_left hc1 hv1 hdpos b₁.1.val hb1_lt
      have h2 := mvEdgeAt_d_left hc1 hv1 hdpos b₂.1.val hb2_lt
      have hfin := mvEdgeAt_inj d.vertices hdpos hd.2.1 (h1.trans (h.trans h2.symm))
      have hv := congrArg Fin.val hfin; dsimp at hv; omega
    exact ⟨_, List.getElem_mem _, _, List.getElem_mem _, hne_e,
      ⟨b₁.2, hb1_p.1, hb1_p.2.1, hq1⟩, ⟨b₂.2, hb2_p.1, hb2_p.2.1, hq2⟩⟩
  have hq_lab_e : e.label q = some c2 := by rw [← hrest_lab q hq_rest]; exact hq_lab_d
  -- Split both inner sums into rest-double-points and non-rest-double-points
  have hsplit : ∀ (x : MVDiagram),
      (∑ p ∈ (mvCrossings x).filter (fun p => x.label p = some c1), z2 (interlaces x p q)) =
      (∑ p ∈ (mvCrossings x).filter (fun p => x.label p = some c1 ∧ mvDoublePoint (mvPathEdges rest) p),
        z2 (interlaces x p q)) +
      (∑ p ∈ (mvCrossings x).filter (fun p => x.label p = some c1 ∧ ¬ mvDoublePoint (mvPathEdges rest) p),
        z2 (interlaces x p q)) := by
    intro x
    rw [← Finset.sum_filter_add_sum_filter_not ((mvCrossings x).filter (fun p => x.label p = some c1))
      (fun p => mvDoublePoint (mvPathEdges rest) p)]
    simp only [Finset.filter_filter]
  rw [hsplit d, hsplit e]
  -- Rest parts are equal
  have hrest_part :
      (∑ p ∈ (mvCrossings d).filter (fun p => d.label p = some c1 ∧ mvDoublePoint (mvPathEdges rest) p),
        z2 (interlaces d p q)) =
      (∑ p ∈ (mvCrossings e).filter (fun p => e.label p = some c1 ∧ mvDoublePoint (mvPathEdges rest) p),
        z2 (interlaces e p q)) := by
    have hset : (mvCrossings d).filter (fun p => d.label p = some c1 ∧ mvDoublePoint (mvPathEdges rest) p) =
        (mvCrossings e).filter (fun p => e.label p = some c1 ∧ mvDoublePoint (mvPathEdges rest) p) := by
      ext p
      simp only [Finset.mem_filter, mem_mvCrossings_iff hd, mem_mvCrossings_iff he]
      have hce1 : mvClosedEdges d.vertices = mvPathEdges rest ++ mvPathEdges oldArc := by
        rw [hv1]; exact mvClosedEdges_mvJoin hc1
      have hce2 : mvClosedEdges e.vertices = mvPathEdges rest ++ mvPathEdges newArc := by
        rw [hv2]; exact mvClosedEdges_mvJoin hc2
      constructor
      · rintro ⟨_, hlab, hrr⟩
        refine ⟨?_, by rw [← hrest_lab p hrr]; exact hlab, hrr⟩
        rcases hrr with ⟨e1, he1, e2, he2, hne_e, hi1, hi2⟩
        exact ⟨e1, by rw [hce2]; exact List.mem_append_left _ he1,
               e2, by rw [hce2]; exact List.mem_append_left _ he2, hne_e, hi1, hi2⟩
      · rintro ⟨_, hlab, hrr⟩
        refine ⟨?_, by rw [hrest_lab p hrr]; exact hlab, hrr⟩
        rcases hrr with ⟨e1, he1, e2, he2, hne_e, hi1, hi2⟩
        exact ⟨e1, by rw [hce1]; exact List.mem_append_left _ he1,
               e2, by rw [hce1]; exact List.mem_append_left _ he2, hne_e, hi1, hi2⟩
    rw [hset]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_filter] at hp
    exact z2_congr (mvDetour_rest_interlaces_iff hd he hc1 hc2 hv1 hv2 hp.2.2 hq_rest)
  rw [hrest_part]
  congr 1
  -- Arc parts are equal via mvDetour_arc_sum_eq + polygon_two_paths_parity!
  rw [mvDetour_arc_sum_eq hd hc1 hv1 ha1 hc12 hq_rest hq_lab_d hi12 hb2_lt hb1_p.1 hb1_p.2.1 hb2_p.1 hb2_p.2.1 hq1 hq2,
      mvDetour_arc_sum_eq he hc2 hv2 ha2 hc12 hq_rest hq_lab_e hi12 hb2_lt hb1_p.1 hb1_p.2.1 hb2_p.1 hb2_p.2.1 hq1 hq2]
  let poly : List MVPlane := q :: (rest.drop (b₁.1.val + 1)).take (b₂.1.val - b₁.1.val)
  have hpoly_len : poly.length = b₂.1.val - b₁.1.val + 1 := by
    dsimp [poly]; simp only [List.length_take, List.length_drop]; omega
  -- Verify the non-degeneracy hypotheses of polygon_two_paths_parity for poly, oldArc, newArc
  have hhead_eq : oldArc.head! = newArc.head! := by
    have h1 := hc1.2.2.1.symm.trans hc2.2.2.1
    cases oldArc with
    | nil => have := hc1.2.1; simp at this
    | cons a as =>
      cases newArc with
      | nil => have := hc2.2.1; simp at this
      | cons b bs => simp at h1; simp [h1]
  have hlast_eq : oldArc.getLast! = newArc.getLast! := by
    have h1 := hc1.2.2.2.trans hc2.2.2.2.symm
    have hne1 : oldArc ≠ [] := by intro h; have := hc1.2.1; simp [h] at this
    have hne2 : newArc ≠ [] := by intro h; have := hc2.2.1; simp [h] at this
    rw [List.getLast?_eq_some_getLast hne1, List.getLast?_eq_some_getLast hne2] at h1
    have h2 := Option.some.inj h1
    rw [List.getLast!_eq_getLast?_getD, List.getLast!_eq_getLast?_getD,
        List.getLast?_eq_some_getLast hne1, List.getLast?_eq_some_getLast hne2]
    simp [h2]
  -- Helper: check poly hypotheses for any valid diagram x = mvJoin rest arc
  have hpoly_check : ∀ (x : MVDiagram) (arc : List MVPlane) (hx : x.Valid) (hcx : mvCuts rest arc)
      (hvx : x.vertices = mvJoin rest arc),
      (∀ p ∈ poly, ∀ a ∈ arc, p ≠ a) ∧
      (∀ ep ∈ mvClosedEdges poly, ∀ a ∈ arc, ¬ mvInterior ep a) ∧
      (∀ f ∈ mvPathEdges arc, ∀ p ∈ poly, ¬ mvInterior f p) ∧
      (∀ ep ∈ mvClosedEdges poly, ep.1 ≠ ep.2) ∧
      (∀ f ∈ mvPathEdges arc, f.1 ≠ f.2) := by
    intro x arc hx hcx hvx
    have hxpos : 0 < x.vertices.length := by have := hx.1; omega
    have hce : mvClosedEdges x.vertices = mvPathEdges rest ++ mvPathEdges arc := by
      rw [hvx]; exact mvClosedEdges_mvJoin hcx
    have harc_mem_verts : ∀ a ∈ arc, a ∈ x.vertices := by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      by_cases hlt : j < arc.length - 1
      · rw [hvx]; unfold mvJoin
        refine List.mem_append_right _ ?_
        have : arc[j] = arc.dropLast[j]'(by simp; omega) := by simp
        rw [this]; exact List.getElem_mem _
      · have hj_eq : j = arc.length - 1 := by omega
        have hne_a : arc ≠ [] := by intro h; have := hcx.2.1; simp [h] at this
        have hne_r : rest ≠ [] := by intro h; have := hcx.1; simp [h] at this
        have hl := hcx.2.2.2
        rw [List.getLast?_eq_some_getLast hne_a] at hl
        have h0 : arc[j] = rest[0]'(by have := hcx.1; omega) := by
          have : arc.getLast hne_a = arc[j] := by rw [List.getLast_eq_getElem]; congr 1; omega
          rw [← this]
          cases rest with
          | nil => exact absurd rfl hne_r
          | cons r rs => simp at hl; exact hl
        rw [h0, hvx]; unfold mvJoin
        refine List.mem_append_left _ ?_
        have : rest[0]'(by have := hcx.1; omega) = rest.dropLast[0]'(by simp; have := hcx.1; omega) := by simp
        rw [this]; exact List.getElem_mem _
    have hpoly_sub_edges : ∀ ep ∈ mvClosedEdges poly, ∀ y, mvInterior ep y →
        ∃ e_x ∈ mvClosedEdges x.vertices, mvInterior e_x y := by
      intro ep hep y hy
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hep
      rw [mvClosedEdges_length poly (by omega)] at hk
      rw [mvClosedEdges_getElem poly (by omega) k hk] at hy
      have hpoly_getS : ∀ m (hm1 : 1 ≤ m) (hm2 : m ≤ b₂.1.val - b₁.1.val),
          poly[m]'(by omega) = rest[b₁.1.val + m]'(by omega) := by
        intro m hm1 hm2
        cases m with
        | zero => omega
        | succ m' => dsimp [poly]; simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
      by_cases hk0 : k = 0
      · subst hk0
        have he0 : mvEdgeAt poly (by omega) ⟨0, by omega⟩ =
            (mvInterpolate ((mvPathEdges rest)[b₁.1.val]'(by rw [mvPathEdges_length]; exact hb1_lt)) b₁.2,
             ((mvPathEdges rest)[b₁.1.val]'(by rw [mvPathEdges_length]; exact hb1_lt)).2) := by
          unfold mvEdgeAt
          rw [hq1, mvPathEdges_getElem rest b₁.1.val hb1_lt]
          refine Prod.ext rfl ?_
          have hmod : (0 + 1) % poly.length = 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod]
          exact hpoly_getS 1 (by omega) (by omega)
        rw [he0, mvInterior_sub_right hb1_p.1 hb1_p.2.1] at hy
        rcases hy with ⟨t, ht0, ht1, hty⟩
        exact ⟨_, by rw [hce]; exact List.mem_append_left _ (List.getElem_mem _),
          ⟨t, by have := hb1_p.1; linarith, ht1, hty⟩⟩
      · by_cases hkl : k = b₂.1.val - b₁.1.val
        · subst hkl
          have hel : mvEdgeAt poly (by omega) ⟨b₂.1.val - b₁.1.val, by omega⟩ =
              (((mvPathEdges rest)[b₂.1.val]'(by rw [mvPathEdges_length]; exact hb2_lt)).1,
               mvInterpolate ((mvPathEdges rest)[b₂.1.val]'(by rw [mvPathEdges_length]; exact hb2_lt)) b₂.2) := by
            unfold mvEdgeAt
            rw [hq2, mvPathEdges_getElem rest b₂.1.val hb2_lt]
            refine Prod.ext ?_ ?_
            · show poly[b₂.1.val - b₁.1.val]'(by omega) = rest[b₂.1.val]'(by omega)
              rw [hpoly_getS (b₂.1.val - b₁.1.val) (by omega) (le_refl _)]; congr 1; omega
            · have hmod : (b₂.1.val - b₁.1.val + 1) % poly.length = 0 := by
                have : b₂.1.val - b₁.1.val + 1 = poly.length := by omega
                rw [this, Nat.mod_self]
              simp only [hmod]; rfl
          rw [hel, mvInterior_sub_left hb2_p.1 hb2_p.2.1] at hy
          rcases hy with ⟨t, ht0, ht1, hty⟩
          exact ⟨_, by rw [hce]; exact List.mem_append_left _ (List.getElem_mem _),
            ⟨t, ht0, by have := hb2_p.2.1; linarith, hty⟩⟩
        · have hem : mvEdgeAt poly (by omega) ⟨k, hk⟩ =
              (mvPathEdges rest)[b₁.1.val + k]'(by rw [mvPathEdges_length]; omega) := by
            unfold mvEdgeAt
            rw [mvPathEdges_getElem rest (b₁.1.val + k) (by omega)]
            refine Prod.ext (hpoly_getS k (by omega) (by omega)) ?_
            have hmod : (k + 1) % poly.length = k + 1 := Nat.mod_eq_of_lt (by omega)
            simp only [hmod]
            show poly[k + 1]'(by omega) = rest[b₁.1.val + k + 1]'(by omega)
            exact (hpoly_getS (k + 1) (by omega) (by omega)).trans (by congr 1)
          rw [hem] at hy
          exact ⟨_, by rw [hce]; exact List.mem_append_left _ (List.getElem_mem _), hy⟩
    have hq_not_in_verts : q ∉ x.vertices := fun hqv =>
      hx.2.2.1 q hqv _ (by rw [hce]; exact List.mem_append_left _ (List.getElem_mem _))
        ⟨b₁.2, hb1_p.1, hb1_p.2.1, hq1⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- Disjoint vertices of poly and arc
      intro p hp a ha hpa
      subst hpa
      have ha_v := harc_mem_verts p ha
      dsimp [poly] at hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hq_not_in_verts ha_v
      · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hp'
        simp only [List.length_take, List.length_drop] at hm
        simp only [List.getElem_take, List.getElem_drop] at ha ⊢
        -- rest[b₁ + 1 + m] is at index 0 < b₁ + 1 + m < rest.length - 1 in x.vertices
        have hidx1 : b₁.1.val + 1 + m < rest.length - 1 := by omega
        have hxv1 : x.vertices[b₁.1.val + 1 + m]'(by rw [hvx, mvJoin_length]; omega) = rest[b₁.1.val + 1 + m]'(by omega) :=
          mvJoin_getElem_left hvx (b₁.1.val + 1 + m) hidx1 _
        obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem ha
        by_cases hjlt : j < arc.length - 1
        · have hxv2 : x.vertices[rest.length - 1 + j]'(by rw [hvx, mvJoin_length]; omega) = arc[j]'hj :=
            mvJoin_getElem_right hvx j hjlt _
          have heq_v : x.vertices[b₁.1.val + 1 + m]'(by rw [hvx, mvJoin_length]; omega) =
              x.vertices[rest.length - 1 + j]'(by rw [hvx, mvJoin_length]; omega) := by
            rw [hxv1, hxv2, hj_eq]
          have := (List.Nodup.getElem_inj_iff hx.2.1).mp heq_v
          omega
        · have hj_last : j = arc.length - 1 := by omega
          have hne_a : arc ≠ [] := by intro h; have := hcx.2.1; simp [h] at this
          have hne_r : rest ≠ [] := by intro h; have := hcx.1; simp [h] at this
          have h0 : arc[j]'hj = rest[0]'(by have := hcx.1; omega) := by
            have hl := hcx.2.2.2
            rw [List.getLast?_eq_some_getLast hne_a] at hl
            have : arc.getLast hne_a = arc[j]'hj := by rw [List.getLast_eq_getElem]; congr 1; omega
            rw [← this]
            cases rest with
            | nil => exact absurd rfl hne_r
            | cons r rs => simp at hl; exact hl
          have hxv0 : x.vertices[0]'hxpos = rest[0]'(by have := hcx.1; omega) :=
            mvJoin_getElem_left hvx 0 (by have := hcx.1; omega) hxpos
          have heq_v : x.vertices[b₁.1.val + 1 + m]'(by rw [hvx, mvJoin_length]; omega) = x.vertices[0]'hxpos := by
            rw [hxv1, hxv0, ← h0, hj_eq]
          have := (List.Nodup.getElem_inj_iff hx.2.1).mp heq_v
          omega
    · -- No vertex of arc lies in interior of any edge of poly
      intro ep hep a ha hint
      obtain ⟨e_x, he_x, hix⟩ := hpoly_sub_edges ep hep a hint
      exact hx.2.2.1 a (harc_mem_verts a ha) e_x he_x hix
    · -- No vertex of poly lies in interior of any edge of arc
      intro f hf p hp hint
      have hf_x : f ∈ mvClosedEdges x.vertices := by rw [hce]; exact List.mem_append_right _ hf
      dsimp [poly] at hp
      rcases List.mem_cons.mp hp with hpq | hp'
      · rw [hpq] at hint
        have hm1 : (mvPathEdges rest)[b₁.1.val]'(by rw [mvPathEdges_length]; exact hb1_lt) ∈ mvClosedEdges x.vertices := by
          rw [hce]; exact List.mem_append_left _ (List.getElem_mem _)
        have hm2 : (mvPathEdges rest)[b₂.1.val]'(by rw [mvPathEdges_length]; exact hb2_lt) ∈ mvClosedEdges x.vertices := by
          rw [hce]; exact List.mem_append_left _ (List.getElem_mem _)
        have hne12 : (mvPathEdges rest)[b₁.1.val]'(by rw [mvPathEdges_length]; exact hb1_lt) ≠
            (mvPathEdges rest)[b₂.1.val]'(by rw [mvPathEdges_length]; exact hb2_lt) := by
          intro h
          have h1 := mvEdgeAt_d_left hcx hvx hxpos b₁.1.val hb1_lt
          have h2 := mvEdgeAt_d_left hcx hvx hxpos b₂.1.val hb2_lt
          have hfin := mvEdgeAt_inj x.vertices hxpos hx.2.1 (h1.trans (h.trans h2.symm))
          have hv := congrArg Fin.val hfin; dsimp at hv; omega
        have h3 := (hx.2.2.2.1 _ hm1 _ hm2 hne12 q ⟨b₁.2, hb1_p.1, hb1_p.2.1, hq1⟩ ⟨b₂.2, hb2_p.1, hb2_p.2.1, hq2⟩).2 f hf_x hint
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
        rw [mvPathEdges_length] at hj
        rcases h3 with h3 | h3
        · have h1 := mvEdgeAt_d_right hcx hvx hxpos j hj
          have h2 := mvEdgeAt_d_left hcx hvx hxpos b₁.1.val hb1_lt
          have hfin := mvEdgeAt_inj x.vertices hxpos hx.2.1 (h1.trans (h3.trans h2.symm))
          have hv := congrArg Fin.val hfin; dsimp at hv; omega
        · have h1 := mvEdgeAt_d_right hcx hvx hxpos j hj
          have h2 := mvEdgeAt_d_left hcx hvx hxpos b₂.1.val hb2_lt
          have hfin := mvEdgeAt_inj x.vertices hxpos hx.2.1 (h1.trans (h3.trans h2.symm))
          have hv := congrArg Fin.val hfin; dsimp at hv; omega
      · -- Other vertices of poly are vertices of x!
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hp'
        simp only [List.length_take, List.length_drop] at hm
        simp only [List.getElem_take, List.getElem_drop] at hint ⊢
        have hv_mem : rest[b₁.1.val + 1 + m]'(by omega) ∈ x.vertices := by
          rw [hvx]; unfold mvJoin
          refine List.mem_append_left _ ?_
          have : rest[b₁.1.val + 1 + m]'(by omega) = rest.dropLast[b₁.1.val + 1 + m]'(by simp; omega) := by simp
          rw [this]; exact List.getElem_mem _
        exact hx.2.2.1 _ hv_mem f hf_x hint
    · -- Every edge of poly has distinct endpoints
      intro ep hep heq
      have hmid_in : mvInterior ep ep.1 := ⟨1/2, by norm_num, by norm_num, by unfold mvInterpolate; rw [heq]; exact Prod.ext (by ring) (by ring)⟩
      obtain ⟨e_x, he_x, hix⟩ := hpoly_sub_edges ep hep ep.1 hmid_in
      -- ep.1 ∈ poly, so either ep.1 = q or ep.1 ∈ x.vertices
      have hep1 : ep.1 ∈ poly := by
        have hmem := List.of_mem_zip hep
        rcases List.mem_append.mp hmem.1 with h | h
        · exact h
        · exact List.mem_of_mem_take h
      dsimp [poly] at hep1
      rcases List.mem_cons.mp hep1 with hq_ep | hv_ep
      · -- ep.1 = q, so ep.2 = q too! But ep.2 ∈ poly is rest[b₁+1] or rest[b₂] ∈ x.vertices, contradicting q ∉ x.vertices!
        have hep2 : ep.2 ∈ poly := by
          have hmem := List.of_mem_zip hep
          rcases List.mem_append.mp (List.mem_of_mem_tail hmem.2) with h | h
          · exact h
          · exact List.mem_of_mem_take h
        obtain ⟨k, hk, hkep⟩ := List.getElem_of_mem hep
        rw [mvClosedEdges_length poly (by omega)] at hk
        rw [mvClosedEdges_getElem poly (by omega) k hk] at hkep
        have hk0 : k = 0 := by
          by_contra hk_ne
          have h1 : ep.1 = rest[b₁.1.val + k]'(by omega) := by
            rw [← hkep]; unfold mvEdgeAt
            cases k with
            | zero => exact absurd rfl hk_ne
            | succ m => dsimp [poly]; simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
          have hv_mem : rest[b₁.1.val + k]'(by omega) ∈ x.vertices := by
            rw [hvx]; unfold mvJoin; refine List.mem_append_left _ ?_
            have : rest[b₁.1.val + k]'(by omega) = rest.dropLast[b₁.1.val + k]'(by simp; omega) := by simp
            rw [this]; exact List.getElem_mem _
          rw [← h1, hq_ep] at hv_mem
          exact hq_not_in_verts hv_mem
        subst hk0
        have h2 : ep.2 = rest[b₁.1.val + 1]'(by omega) := by
          rw [← hkep]; unfold mvEdgeAt
          have hmod : (0 + 1) % poly.length = 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod]
          dsimp [poly]; simp only [List.getElem_take, List.getElem_drop]
        have hv_mem : rest[b₁.1.val + 1]'(by omega) ∈ x.vertices := by
          rw [hvx]; unfold mvJoin; refine List.mem_append_left _ ?_
          have : rest[b₁.1.val + 1]'(by omega) = rest.dropLast[b₁.1.val + 1]'(by simp; omega) := by simp
          rw [this]; exact List.getElem_mem _
        rw [← h2, ← heq, hq_ep] at hv_mem
        exact hq_not_in_verts hv_mem
      · obtain ⟨m, hm, hm_eq⟩ := List.getElem_of_mem hv_ep
        simp only [List.length_take, List.length_drop] at hm
        simp only [List.getElem_take, List.getElem_drop] at hm_eq
        have hv_mem : ep.1 ∈ x.vertices := by
          rw [← hm_eq, hvx]; unfold mvJoin; refine List.mem_append_left _ ?_
          have : rest[b₁.1.val + 1 + m]'(by omega) = rest.dropLast[b₁.1.val + 1 + m]'(by simp; omega) := by simp
          rw [this]; exact List.getElem_mem _
        exact hx.2.2.1 ep.1 hv_mem e_x he_x hix
    · -- Every edge of arc has distinct endpoints
      intro f hf
      have hf_x : f ∈ mvClosedEdges x.vertices := by rw [hce]; exact List.mem_append_right _ hf
      rw [mvClosedEdges_eq_map x.vertices hxpos] at hf_x
      rcases List.mem_map.mp hf_x with ⟨i, _, rfl⟩
      exact mvEdgeAt_ne x.vertices hx.1 hx.2.1 i
  obtain ⟨hd1, hd2, hd3, hd4, hd5⟩ := hpoly_check d oldArc hd hc1 hv1
  obtain ⟨he1, he2, he3, _, he5⟩ := hpoly_check e newArc he hc2 hv2
  exact polygon_two_paths_parity poly oldArc newArc (by omega) hc1.2.1 hc2.2.1
    hhead_eq hlast_eq hd1 he1 hd2 he2 hd3 he3 hd4 hd5 he5

private lemma mvInvariant_eq_of_detour {d e : MVDiagram} (hd : d.Valid) (he : e.Valid)
    (hdet : mvDetour d e) : mvInvariant d = mvInvariant e := by
  rcases hdet with ⟨rest, oldArc, newArc, color, hc1, hc2, hv1, hv2, ha1, ha2, hrest_lab⟩
  fin_cases color
  · -- color = 0: neither 1 nor 2 is touched
    unfold mvInvariant
    have h1 := mvDetour_ne_color_crossings hd he hc1 hc2 hv1 hv2 ha1 ha2 hrest_lab (by decide : (1 : MVType) ≠ 0)
    have h2 := mvDetour_ne_color_crossings hd he hc1 hc2 hv1 hv2 ha1 ha2 hrest_lab (by decide : (2 : MVType) ≠ 0)
    rw [h1, h2]
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
    rw [← h1] at hp; rw [← h2] at hq
    simp only [Finset.mem_filter, mem_mvCrossings_iff hd] at hp hq
    have hdp_r : ∀ r, mvDoublePoint (mvClosedEdges d.vertices) r → d.label r ≠ some 0 →
        mvDoublePoint (mvPathEdges rest) r := by
      intro r hr hne0
      obtain ⟨c, hc_lab⟩ := (hd.2.2.2.2 r).mpr hr
      have hne : c ≠ 0 := fun h => hne0 (by rw [hc_lab, h])
      have hdpos : 0 < d.vertices.length := by have := hd.1; omega
      obtain ⟨a₁, a₂, ha12, hiff⟩ := valid_doublePoint_passages hd hr
      have ha1_p := (hiff a₁).mpr (Or.inl rfl)
      have ha2_p := (hiff a₂).mpr (Or.inr rfl)
      have ha1_lt := mvPassage_in_rest_of_ne_color hd hc1 hv1 ha1 hne hc_lab ha1_p
      have ha2_lt := mvPassage_in_rest_of_ne_color hd hc1 hv1 ha1 hne hc_lab ha2_p
      have h1' := mvEdgeAt_d_left hc1 hv1 hdpos a₁.1.val ha1_lt
      have h2' := mvEdgeAt_d_left hc1 hv1 hdpos a₂.1.val ha2_lt
      have hne_i : a₁.1 ≠ a₂.1 := by
        intro heqi
        have ht : a₁.2 = a₂.2 := by
          have := ha1_p.2.2.trans ha2_p.2.2.symm
          rw [heqi] at this
          exact mvInterpolate_inj (mvEdgeAt_ne d.vertices hd.1 hd.2.1 a₂.1) this
        exact passLt_asymm ha12 (Prod.ext heqi ht ▸ ha12)
      have hne_e : (mvPathEdges rest)[a₁.1.val]'(by rw [mvPathEdges_length]; exact ha1_lt) ≠
          (mvPathEdges rest)[a₂.1.val]'(by rw [mvPathEdges_length]; exact ha2_lt) := by
        intro h; apply hne_i; apply mvEdgeAt_inj d.vertices hdpos hd.2.1; rw [h1', h2', h]
      exact ⟨_, List.getElem_mem _, _, List.getElem_mem _, hne_e,
        ⟨a₁.2, ha1_p.1, ha1_p.2.1, by rw [← h1']; exact ha1_p.2.2⟩,
        ⟨a₂.2, ha2_p.1, ha2_p.2.1, by rw [← h2']; exact ha2_p.2.2⟩⟩
    have hpr := hdp_r p hp.1 (by rw [hp.2]; decide)
    have hqr := hdp_r q hq.1 (by rw [hq.2]; decide)
    exact z2_congr (mvDetour_rest_interlaces_iff hd he hc1 hc2 hv1 hv2 hpr hqr)
  · -- color = 1
    rw [mvInvariant_swap d, mvInvariant_swap e]
    have h := mvDetour_sum_eq_color hd he hc1 hc2 hv1 hv2 ha1 ha2 hrest_lab (by decide : (1 : MVType) ≠ 2)
    simpa [interlaces_symm] using h
  · -- color = 2
    unfold mvInvariant
    have h := mvDetour_sum_eq_color hd he hc1 hc2 hv1 hv2 ha1 ha2 hrest_lab (by decide : (2 : MVType) ≠ 1)
    simpa [interlaces_symm] using h

-- ============================================================
-- Stage 3a: 4-Quadrant IVT (local crossing preservation under
--           homeomorphism) + ZMod m cyclic-order combinatorics
-- ============================================================

/-- Linear functional vanishing on the line through edge e. -/
private def edgeLin (e : MVEdge) (x : MVPlane) : ℝ :=
  (e.2.1 - e.1.1) * (x.2 - e.1.2) - (e.2.2 - e.1.2) * (x.1 - e.1.1)

private lemma edgeLin_interp (e : MVEdge) (t : ℝ) : edgeLin e (mvInterpolate e t) = 0 := by
  unfold edgeLin mvInterpolate; dsimp; ring

private lemma edgeLin_other_interp {e₁ e₂ : MVEdge} {t₁ t₂ : ℝ}
    (hcross : mvInterpolate e₁ t₁ = mvInterpolate e₂ t₂) (u : ℝ) :
    edgeLin e₁ (mvInterpolate e₂ u) = (u - t₂) * mvDet e₁ e₂ := by
  have hx : (1 - t₁) * e₁.1.1 + t₁ * e₁.2.1 = (1 - t₂) * e₂.1.1 + t₂ * e₂.2.1 := congrArg Prod.fst hcross
  have hy : (1 - t₁) * e₁.1.2 + t₁ * e₁.2.2 = (1 - t₂) * e₂.1.2 + t₂ * e₂.2.2 := congrArg Prod.snd hcross
  unfold edgeLin mvInterpolate mvDet; dsimp
  have h1 : (e₁.2.1 - e₁.1.1) * (((1 - t₂) * e₂.1.2 + t₂ * e₂.2.2) - ((1 - t₁) * e₁.1.2 + t₁ * e₁.2.2)) = 0 := by
    rw [hy]; ring
  have h2 : (e₁.2.2 - e₁.1.2) * (((1 - t₂) * e₂.1.1 + t₂ * e₂.2.1) - ((1 - t₁) * e₁.1.1 + t₁ * e₁.2.1)) = 0 := by
    rw [hx]; ring
  linarith

private lemma edgeLin_continuous (e : MVEdge) : Continuous (edgeLin e) := by
  unfold edgeLin
  fun_prop

/-- If a continuous function φ : ℝ → ℝ is nonzero on (0, 1), then φ(0) * φ(1) ≥ 0. -/
private lemma continuous_nonvanishing_Ioo_same_sign {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1)) (hnz : ∀ s ∈ Set.Ioo (0 : ℝ) 1, φ s ≠ 0) :
    0 ≤ φ 0 * φ 1 := by
  by_contra hneg
  push Not at hneg
  have hcases : (φ 0 < 0 ∧ 0 < φ 1) ∨ (0 < φ 0 ∧ φ 1 < 0) := by
    rcases lt_or_ge (φ 0) 0 with h0 | h0
    · exact Or.inl ⟨h0, by nlinarith⟩
    · have h0' : 0 < φ 0 := lt_of_le_of_ne h0 (fun heq => by rw [← heq, zero_mul] at hneg; linarith)
      exact Or.inr ⟨h0', by nlinarith⟩
  rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hmem : (0 : ℝ) ∈ Set.Icc (φ 0) (φ 1) := ⟨le_of_lt h0, le_of_lt h1⟩
    obtain ⟨s, hs, hφs⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
    have hs0 : s ≠ 0 := fun h => by rw [h] at hφs; linarith
    have hs1 : s ≠ 1 := fun h => by rw [h] at hφs; linarith
    exact hnz s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩ hφs
  · have hmem : (0 : ℝ) ∈ Set.Icc (φ 1) (φ 0) := ⟨le_of_lt h1, le_of_lt h0⟩
    obtain ⟨s, hs, hφs⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
    have hs0 : s ≠ 0 := fun h => by rw [h] at hφs; linarith
    have hs1 : s ≠ 1 := fun h => by rw [h] at hφs; linarith
    exact hnz s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩ hφs

/-- A point on the open segment between two points on distinct rays of crossing edges (e₁, e₂)
never lies on the line of e₁ or the line of e₂. -/
private lemma open_chord_off_lines {e₁ e₂ : MVEdge} {t₁ t₂ u₁ u₂ : ℝ}
    (hcross : mvInterpolate e₁ t₁ = mvInterpolate e₂ t₂) (hdet : mvDet e₁ e₂ ≠ 0)
    (hu1 : u₁ ≠ t₁) (hu2 : u₂ ≠ t₂) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    edgeLin e₁ (mvInterpolate (mvInterpolate e₁ u₁, mvInterpolate e₂ u₂) s) ≠ 0 ∧
    edgeLin e₂ (mvInterpolate (mvInterpolate e₁ u₁, mvInterpolate e₂ u₂) s) ≠ 0 := by
  have hlin : ∀ (e : MVEdge) (a b : MVPlane) (r : ℝ),
      edgeLin e (mvInterpolate (a, b) r) = (1 - r) * edgeLin e a + r * edgeLin e b := by
    intro e a b r; unfold edgeLin mvInterpolate; dsimp; ring
  constructor
  · rw [hlin, edgeLin_interp, mul_zero, zero_add, edgeLin_other_interp hcross u₂]
    exact mul_ne_zero (ne_of_gt hs0) (mul_ne_zero (sub_ne_zero.mpr hu2) hdet)
  · rw [hlin, edgeLin_interp, mul_zero, add_zero]
    have hdet2 : mvDet e₂ e₁ = -mvDet e₁ e₂ := by unfold mvDet; ring
    rw [edgeLin_other_interp hcross.symm u₁, hdet2]
    exact mul_ne_zero (sub_ne_zero.mpr (ne_of_gt hs1))
      (mul_ne_zero (sub_ne_zero.mpr hu1) (neg_ne_zero.mpr hdet))

/-- Combinatorial lemma: a bijection on ZMod m (m ≥ 2) preserving ±1 adjacency is j ↦ c + j or j ↦ c - j. -/
private lemma zmod_adj_bijection {m : ℕ} [NeZero m] (hm : 2 ≤ m) (π : ZMod m → ZMod m)
    (hbij : Function.Bijective π)
    (hadj : ∀ j : ZMod m, π (j + 1) = π j + 1 ∨ π (j + 1) = π j - 1) :
    (∀ j : ZMod m, π j = π 0 + j) ∨ (∀ j : ZMod m, π j = π 0 - j) := by
  have hstep : ∀ (δ : ZMod m), (δ = 1 ∨ δ = -1) → π 1 = π 0 + δ →
      ∀ k : ℕ, k + 1 < m →
        π (k : ZMod m) = π 0 + (k : ZMod m) * δ ∧
        π ((k + 1 : ℕ) : ZMod m) = π 0 + ((k + 1 : ℕ) : ZMod m) * δ := by
    intro δ hδ h1 k
    induction k with
    | zero => intro _; exact ⟨by simp, by simpa using h1⟩
    | succ n ih =>
      intro hlt
      obtain ⟨hn0, hn1⟩ := ih (by omega)
      refine ⟨hn1, ?_⟩
      have hcast : ((n + 1 + 1 : ℕ) : ZMod m) = ((n + 1 : ℕ) : ZMod m) + 1 := by push_cast; ring
      rw [hcast]
      have hadj_n := hadj ((n + 1 : ℕ) : ZMod m)
      have hne_idx : ((n + 1 : ℕ) : ZMod m) + 1 ≠ (n : ZMod m) := by
        intro heq
        have h2 : (2 : ZMod m) = 0 := by
          have h1' : (n : ZMod m) + 2 = (n : ZMod m) + 0 := by
            push_cast at heq
            calc (n : ZMod m) + 2 = (n : ZMod m) + 1 + 1 := by ring
              _ = (n : ZMod m) := heq
              _ = (n : ZMod m) + 0 := by ring
          exact add_left_cancel h1'
        have hdiv : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp (by simpa using h2)
        have hm2 : m ≤ 2 := Nat.le_of_dvd (by decide) hdiv
        omega
      rcases hδ with rfl | rfl
      · rcases hadj_n with h | h
        · rw [h, hn1]; push_cast; ring
        · exfalso
          apply hne_idx
          apply hbij.1
          rw [h, hn1, hn0]; push_cast; ring
      · rcases hadj_n with h | h
        · exfalso
          apply hne_idx
          apply hbij.1
          rw [h, hn1, hn0]; push_cast; ring
        · rw [h, hn1]; push_cast; ring
  have h1 := hadj 0
  simp only [zero_add] at h1
  rcases h1 with h1 | h1
  · left
    intro j
    have hj := j.val_lt
    by_cases hj0 : j.val = 0
    · have : j = 0 := by apply ZMod.val_injective; simp [hj0]
      rw [this]; simp
    · have hpair := hstep 1 (Or.inl rfl) h1 (j.val - 1) (by omega)
      have hcast : (((j.val - 1 + 1 : ℕ) : ZMod m)) = j := by
        have : j.val - 1 + 1 = j.val := by omega
        rw [this, ZMod.natCast_zmod_val]
      have := hpair.2
      rw [hcast] at this
      simpa using this
  · right
    intro j
    have hj := j.val_lt
    by_cases hj0 : j.val = 0
    · have : j = 0 := by apply ZMod.val_injective; simp [hj0]
      rw [this]; simp
    · have hpair := hstep (-1) (Or.inr rfl) (by simpa [sub_eq_add_neg] using h1) (j.val - 1) (by omega)
      have hcast : (((j.val - 1 + 1 : ℕ) : ZMod m)) = j := by
        have : j.val - 1 + 1 = j.val := by omega
        rw [this, ZMod.natCast_zmod_val]
      have := hpair.2
      rw [hcast] at this
      simpa [sub_eq_add_neg] using this

-- ============================================================
-- Stage 3b: Cyclic interlacing invariance on Fin m +
--           curve parametrization γ_d and open arcs arcSet d j
-- ============================================================

private def idxInterlaces {m : ℕ} (a₁ a₂ b₁ b₂ : Fin m) : Prop :=
  (a₁.val < b₁.val ∧ b₁.val < a₂.val ∧ a₂.val < b₂.val) ∨
  (b₁.val < a₁.val ∧ a₁.val < b₂.val ∧ b₂.val < a₂.val)

private lemma idxInterlaces_shift {m : ℕ} (hm : 0 < m) (c : ℕ) (hc : c < m)
    (a₁ a₂ b₁ b₂ : Fin m) (ha : a₁.val < a₂.val) (hb : b₁.val < b₂.val)
    (hab1 : a₁ ≠ b₁) (hab2 : a₁ ≠ b₂) (hab3 : a₂ ≠ b₁) (hab4 : a₂ ≠ b₂) :
    let sh : Fin m → Fin m := fun i => ⟨(c + i.val) % m, Nat.mod_lt _ hm⟩
    idxInterlaces a₁ a₂ b₁ b₂ ↔
      idxInterlaces (min (sh a₁) (sh a₂)) (max (sh a₁) (sh a₂))
        (min (sh b₁) (sh b₂)) (max (sh b₁) (sh b₂)) := by
  intro sh
  have h1 : a₁.val ≠ b₁.val := fun h => hab1 (Fin.ext h)
  have h2 : a₁.val ≠ b₂.val := fun h => hab2 (Fin.ext h)
  have h3 : a₂.val ≠ b₁.val := fun h => hab3 (Fin.ext h)
  have h4 : a₂.val ≠ b₂.val := fun h => hab4 (Fin.ext h)
  have hmod : ∀ x : Fin m, (sh x).val = if c + x.val < m then c + x.val else c + x.val - m := by
    intro x
    dsimp [sh]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have hx := x.isLt
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hmin : ∀ x y : Fin m, (min x y).val = min x.val y.val := fun x y => by
    by_cases h : x ≤ y
    · have hv : x.val ≤ y.val := h
      rw [min_eq_left h, min_eq_left hv]
    · have hv : ¬ x.val ≤ y.val := h
      rw [min_eq_right (le_of_not_ge h), min_eq_right (le_of_not_ge hv)]
  have hmax : ∀ x y : Fin m, (max x y).val = max x.val y.val := fun x y => by
    by_cases h : x ≤ y
    · have hv : x.val ≤ y.val := h
      rw [max_eq_right h, max_eq_right hv]
    · have hv : ¬ x.val ≤ y.val := h
      rw [max_eq_left (le_of_not_ge h), max_eq_left (le_of_not_ge hv)]
  unfold idxInterlaces
  rw [hmin, hmax, hmin, hmax, hmod a₁, hmod a₂, hmod b₁, hmod b₂]
  split_ifs <;> omega

private lemma idxInterlaces_rev {m : ℕ}
    (a₁ a₂ b₁ b₂ : Fin m) (ha : a₁.val < a₂.val) (hb : b₁.val < b₂.val) :
    let rv : Fin m → Fin m := fun i => ⟨m - 1 - i.val, by omega⟩
    idxInterlaces a₁ a₂ b₁ b₂ ↔
      idxInterlaces (rv a₂) (rv a₁) (rv b₂) (rv b₁) := by
  intro rv
  unfold idxInterlaces
  dsimp [rv]
  have ha2 := a₂.isLt; have hb2 := b₂.isLt
  omega

/-- Any map σ : Fin m → Fin m of the form ZMod.val (c + j) or ZMod.val (c - j) preserves interlacing. -/
private lemma idxInterlaces_zmod_aff {m : ℕ} [NeZero m] (c : ZMod m) (sgn : Bool)
    (a₁ a₂ b₁ b₂ : Fin m) (ha : a₁.val < a₂.val) (hb : b₁.val < b₂.val)
    (hab1 : a₁ ≠ b₁) (hab2 : a₁ ≠ b₂) (hab3 : a₂ ≠ b₁) (hab4 : a₂ ≠ b₂) :
    let σ : Fin m → Fin m := fun i =>
      ⟨(if sgn then c + (i.val : ZMod m) else c - (i.val : ZMod m)).val, ZMod.val_lt _⟩
    idxInterlaces a₁ a₂ b₁ b₂ ↔
      idxInterlaces (min (σ a₁) (σ a₂)) (max (σ a₁) (σ a₂))
        (min (σ b₁) (σ b₂)) (max (σ b₁) (σ b₂)) := by
  intro σ
  have hm : 0 < m := NeZero.pos m
  cases sgn
  · -- sgn = false: c - i = (c + (m - 1) + (m - 1 - i)) mod m? Wait: (c + 1) + (m - 1 - i) = c + m - i = c - i (mod m)!
    let c' : ℕ := (c + 1).val
    have hc' : c' < m := ZMod.val_lt _
    let rv : Fin m → Fin m := fun i => ⟨m - 1 - i.val, by omega⟩
    have hσ_eq : ∀ i : Fin m, σ i = ⟨(c' + (rv i).val) % m, Nat.mod_lt _ hm⟩ := by
      intro i
      apply Fin.ext
      dsimp [σ, rv, c']
      have hi := i.isLt
      have h1 : (c + 1).val + (m - 1 - i.val) ≡ (c - (i.val : ZMod m)).val [MOD m] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        have hsub : ((m - 1 - i.val : ℕ) : ZMod m) = (-1 : ZMod m) - (i.val : ZMod m) := by
          have : (m - 1 - i.val) + 1 + i.val = m := by omega
          have hcast : (((m - 1 - i.val) + 1 + i.val : ℕ) : ZMod m) = (m : ZMod m) := by rw [this]
          push_cast at hcast
          rw [ZMod.natCast_self] at hcast
          calc ((m - 1 - i.val : ℕ) : ZMod m)
              = ((m - 1 - i.val : ℕ) : ZMod m) + 1 + (i.val : ZMod m) + (-1 - (i.val : ZMod m)) := by ring
            _ = 0 + (-1 - (i.val : ZMod m)) := by rw [hcast]
            _ = -1 - (i.val : ZMod m) := by ring
        rw [hsub]; ring
      exact (Nat.ModEq.eq_of_lt_of_lt ((Nat.mod_modEq ((c + 1).val + (m - 1 - i.val)) m).trans h1) (Nat.mod_lt _ hm) (ZMod.val_lt _)).symm
    have hrv_inj : Function.Injective rv := fun x y hxy => by
      have := congrArg Fin.val hxy; dsimp [rv] at this; have := x.isLt; have := y.isLt; exact Fin.ext (by omega)
    have hrev := idxInterlaces_rev a₁ a₂ b₁ b₂ ha hb
    dsimp only at hrev
    rw [hrev]
    have hsh := idxInterlaces_shift hm c' hc' (rv a₂) (rv a₁) (rv b₂) (rv b₁)
      (by dsimp [rv]; have := a₂.isLt; omega) (by dsimp [rv]; have := b₂.isLt; omega)
      (fun h => hab4 (hrv_inj h)) (fun h => hab3 (hrv_inj h))
      (fun h => hab2 (hrv_inj h)) (fun h => hab1 (hrv_inj h))
    dsimp only at hsh
    rw [hsh]
    simp only [← hσ_eq, min_comm (σ a₂) (σ a₁), max_comm (σ a₂) (σ a₁),
      min_comm (σ b₂) (σ b₁), max_comm (σ b₂) (σ b₁)]
  · -- sgn = true: c + i
    have hσ_eq : ∀ i : Fin m, σ i = ⟨(c.val + i.val) % m, Nat.mod_lt _ hm⟩ := by
      intro i
      apply Fin.ext
      dsimp [σ]
      have h1 : c.val + i.val ≡ (c + (i.val : ZMod m)).val [MOD m] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact (Nat.ModEq.eq_of_lt_of_lt ((Nat.mod_modEq (c.val + i.val) m).trans h1) (Nat.mod_lt _ hm) (ZMod.val_lt _)).symm
    have hsh := idxInterlaces_shift hm c.val (ZMod.val_lt c) a₁ a₂ b₁ b₂ ha hb hab1 hab2 hab3 hab4
    dsimp only at hsh
    rw [hsh]
    simp only [← hσ_eq]

-- ============================================================
-- Stage 3c: Periodic curve mvCurve, sorted passages, open arcs
-- ============================================================

private noncomputable def mvCurve (d : MVDiagram) (hpos : 0 < d.vertices.length) (s : ℝ) : MVPlane :=
  let n := d.vertices.length
  let k : ℕ := ((Int.floor s) % (n : ℤ)).toNat
  let t : ℝ := s - (Int.floor s : ℝ)
  mvInterpolate (mvEdgeAt d.vertices hpos ⟨k % n, Nat.mod_lt _ hpos⟩) t

private lemma mvCurve_on_edge (d : MVDiagram) (hpos : 0 < d.vertices.length)
    (i : Fin d.vertices.length) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    mvCurve d hpos ((i.val : ℝ) + t) = mvInterpolate (mvEdgeAt d.vertices hpos i) t := by
  unfold mvCurve
  have hfl : Int.floor ((i.val : ℝ) + t) = (i.val : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  simp only [hfl, Int.cast_natCast, add_sub_cancel_left]
  have hmod : ((i.val : ℤ) % (d.vertices.length : ℤ)).toNat % d.vertices.length = i.val := by
    have h1 : (i.val : ℤ) % (d.vertices.length : ℤ) = (i.val : ℤ) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr i.isLt)
    rw [h1, Int.toNat_natCast, Nat.mod_eq_of_lt i.isLt]
  congr 1; congr 1; exact Fin.ext hmod

private lemma mvCurve_add_n (d : MVDiagram) (hpos : 0 < d.vertices.length) (s : ℝ) :
    mvCurve d hpos (s + (d.vertices.length : ℝ)) = mvCurve d hpos s := by
  unfold mvCurve
  have hfl : Int.floor (s + (d.vertices.length : ℝ)) = Int.floor s + (d.vertices.length : ℤ) := by
    have := Int.floor_add_intCast s (d.vertices.length : ℤ)
    simp
  simp only [hfl, Int.add_emod_right, Int.cast_add, Int.cast_natCast]
  congr 1; ring

private lemma mvCurve_eq_at_int (d : MVDiagram) (hpos : 0 < d.vertices.length) (k : ℤ) :
    mvCurve d hpos (k : ℝ) = d.vertices[(k % (d.vertices.length : ℤ)).toNat % d.vertices.length]'(Nat.mod_lt _ hpos) := by
  unfold mvCurve
  simp only [Int.floor_intCast, sub_self, mvInterpolate, mvEdgeAt]
  exact Prod.ext (by simp) (by simp)

private lemma mvCurve_on_int_Ico (d : MVDiagram) (hpos : 0 < d.vertices.length) (k : ℤ)
    {s : ℝ} (hs0 : (k : ℝ) ≤ s) (hs1 : s < (k : ℝ) + 1) :
    mvCurve d hpos s =
      mvInterpolate (mvEdgeAt d.vertices hpos ⟨(k % (d.vertices.length : ℤ)).toNat % d.vertices.length, Nat.mod_lt _ hpos⟩)
        (s - (k : ℝ)) := by
  unfold mvCurve
  have hfl : Int.floor s = k := Int.floor_eq_iff.mpr ⟨hs0, hs1⟩
  simp only [hfl]

private lemma mvCurve_on_int_Icc (d : MVDiagram) (hpos : 0 < d.vertices.length) (k : ℤ)
    {s : ℝ} (hs0 : (k : ℝ) ≤ s) (hs1 : s ≤ (k : ℝ) + 1) :
    mvCurve d hpos s =
      mvInterpolate (mvEdgeAt d.vertices hpos ⟨(k % (d.vertices.length : ℤ)).toNat % d.vertices.length, Nat.mod_lt _ hpos⟩)
        (s - (k : ℝ)) := by
  rcases lt_or_eq_of_le hs1 with hlt | rfl
  · exact mvCurve_on_int_Ico d hpos k hs0 hlt
  · have hcast : (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) := by push_cast; ring
    rw [hcast, mvCurve_eq_at_int]
    unfold mvInterpolate mvEdgeAt
    have hsub : ((k + 1 : ℤ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
    rw [hsub]
    have hidx : (((k % (d.vertices.length : ℤ)).toNat % d.vertices.length) + 1) % d.vertices.length =
        ((k + 1) % (d.vertices.length : ℤ)).toNat % d.vertices.length := by
      have hn : (0 : ℤ) < d.vertices.length := Int.natCast_pos.mpr hpos
      have hm1 : 0 ≤ k % (d.vertices.length : ℤ) := Int.emod_nonneg k (ne_of_gt hn)
      have hm2 : 0 ≤ (k + 1) % (d.vertices.length : ℤ) := Int.emod_nonneg (k + 1) (ne_of_gt hn)
      have h1 : (((((k % (d.vertices.length : ℤ)).toNat % d.vertices.length + 1) % d.vertices.length : ℕ)) : ℤ) =
          (k + 1) % (d.vertices.length : ℤ) := by
        rw [Int.natCast_emod, Nat.cast_add, Int.natCast_emod, Int.toNat_of_nonneg hm1,
            Int.emod_emod, Nat.cast_one, Int.add_emod, Int.emod_emod, ← Int.add_emod]
      have h2 : ((((k + 1) % (d.vertices.length : ℤ)).toNat % d.vertices.length : ℕ) : ℤ) =
          (k + 1) % (d.vertices.length : ℤ) := by
        rw [Int.natCast_emod, Int.toNat_of_nonneg hm2, Int.emod_emod]
      exact Int.ofNat.inj (h1.trans h2.symm)
    have hveq : d.vertices[((k + 1) % (d.vertices.length : ℤ)).toNat % d.vertices.length]'(Nat.mod_lt _ hpos) =
        d.vertices[(((k % (d.vertices.length : ℤ)).toNat % d.vertices.length) + 1) % d.vertices.length]'(Nat.mod_lt _ hpos) := by
      congr 1; exact hidx.symm
    refine Prod.ext ?_ ?_
    · dsimp; simp only [sub_self, zero_mul, zero_add, one_mul]; exact congrArg Prod.fst hveq
    · dsimp; simp only [sub_self, zero_mul, zero_add, one_mul]; exact congrArg Prod.snd hveq

private lemma mvCurve_continuous (d : MVDiagram) (hpos : 0 < d.vertices.length) :
    Continuous (mvCurve d hpos) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  let k : ℤ := Int.floor s₀
  have hge : (k : ℝ) ≤ s₀ := Int.floor_le s₀
  have hlt : s₀ < (k : ℝ) + 1 := Int.lt_floor_add_one s₀
  have hcont_seg : ∀ (m : ℤ),
      Continuous (fun s : ℝ =>
        mvInterpolate (mvEdgeAt d.vertices hpos ⟨(m % (d.vertices.length : ℤ)).toNat % d.vertices.length, Nat.mod_lt _ hpos⟩)
          (s - (m : ℝ))) := by
    intro m; unfold mvInterpolate; fun_prop
  rcases lt_or_eq_of_le hge with hgt | hkeq
  · have hev : mvCurve d hpos =ᶠ[nhds s₀] fun s =>
        mvInterpolate (mvEdgeAt d.vertices hpos ⟨(k % (d.vertices.length : ℤ)).toNat % d.vertices.length, Nat.mod_lt _ hpos⟩)
          (s - (k : ℝ)) := by
      filter_upwards [Ioo_mem_nhds hgt hlt] with s hs
      exact mvCurve_on_int_Ico d hpos k (le_of_lt hs.1) hs.2
    exact (hcont_seg k).continuousAt.congr hev.symm
  · -- s₀ = k : ℤ; continuous from left on [k-1, k] and from right on [k, k+1]
    have hright : ContinuousWithinAt (mvCurve d hpos) (Set.Ici s₀) s₀ := by
      have hev : mvCurve d hpos =ᶠ[nhdsWithin s₀ (Set.Ici s₀)] fun s =>
          mvInterpolate (mvEdgeAt d.vertices hpos ⟨(k % (d.vertices.length : ℤ)).toNat % d.vertices.length, Nat.mod_lt _ hpos⟩)
            (s - (k : ℝ)) := by
        filter_upwards [Ico_mem_nhdsGE (by linarith : s₀ < (k : ℝ) + 1)] with s hs
        exact mvCurve_on_int_Ico d hpos k (by linarith [hs.1]) hs.2
      exact (hcont_seg k).continuousWithinAt.congr_of_eventuallyEq hev (mvCurve_on_int_Ico d hpos k (le_of_eq hkeq) hlt)
    have hleft : ContinuousWithinAt (mvCurve d hpos) (Set.Iic s₀) s₀ := by
      have hkm1 : ((k - 1 : ℤ) : ℝ) < s₀ := by push_cast; linarith
      have hev : mvCurve d hpos =ᶠ[nhdsWithin s₀ (Set.Iic s₀)] fun s =>
          mvInterpolate (mvEdgeAt d.vertices hpos ⟨((k - 1) % (d.vertices.length : ℤ)).toNat % d.vertices.length, Nat.mod_lt _ hpos⟩)
            (s - ((k - 1 : ℤ) : ℝ)) := by
        filter_upwards [Ioc_mem_nhdsLE hkm1] with s hs
        exact mvCurve_on_int_Icc d hpos (k - 1) (le_of_lt hs.1) (by push_cast; linarith [hs.2])
      exact (hcont_seg (k - 1)).continuousWithinAt.congr_of_eventuallyEq hev
        (mvCurve_on_int_Icc d hpos (k - 1) (le_of_lt hkm1) (by push_cast; linarith))
    have hunion : ContinuousWithinAt (mvCurve d hpos) (Set.Iic s₀ ∪ Set.Ici s₀) s₀ :=
      hleft.union hright
    rw [Set.Iic_union_Ici] at hunion
    exact hunion.continuousAt Filter.univ_mem

private lemma mvCurve_mem_trace (d : MVDiagram) (hpos : 0 < d.vertices.length) (s : ℝ) :
    mvCurve d hpos s ∈ mvTrace (mvClosedEdges d.vertices) := by
  unfold mvCurve
  refine ⟨mvEdgeAt d.vertices hpos ⟨((Int.floor s) % (d.vertices.length : ℤ)).toNat % d.vertices.length, Nat.mod_lt _ hpos⟩,
    ?_, s - Int.floor s, sub_nonneg.mpr (Int.floor_le s),
    le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one s)), rfl⟩
  rw [mvClosedEdges_eq_map d.vertices hpos]
  exact List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩

private lemma mvTrace_subset_mvCurve_Ico (d : MVDiagram) (hpos : 0 < d.vertices.length) :
    mvTrace (mvClosedEdges d.vertices) ⊆ mvCurve d hpos '' Set.Ico 0 (d.vertices.length : ℝ) := by
  rintro p ⟨e, he, t, ht0, ht1, rfl⟩
  rw [mvClosedEdges_eq_map d.vertices hpos] at he
  rcases List.mem_map.mp he with ⟨i, _, rfl⟩
  rcases lt_or_eq_of_le ht1 with hlt | rfl
  · refine ⟨(i.val : ℝ) + t, ⟨by positivity, ?_⟩, mvCurve_on_edge d hpos i ht0 hlt⟩
    have : (i.val : ℝ) + 1 ≤ (d.vertices.length : ℝ) := by exact_mod_cast i.isLt
    linarith
  · -- t = 1: equals vertex (i + 1) % n at s = ((i + 1) % n : ℝ)
    let j : Fin d.vertices.length := ⟨(i.val + 1) % d.vertices.length, Nat.mod_lt _ hpos⟩
    refine ⟨(j.val : ℝ) + 0, ⟨by positivity, ?_⟩, ?_⟩
    · have : (j.val : ℝ) < (d.vertices.length : ℝ) := by exact_mod_cast j.isLt
      linarith
    · rw [mvCurve_on_edge d hpos j (le_refl 0) (by norm_num)]
      unfold mvInterpolate mvEdgeAt
      exact Prod.ext (by simp [j]) (by simp [j])

private lemma mvCurve_inj_off_dp {d : MVDiagram} (hd : d.Valid) (hpos : 0 < d.vertices.length)
    {s₁ s₂ : ℝ} (hs1 : s₁ ∈ Set.Ico (0 : ℝ) d.vertices.length)
    (hs2 : s₂ ∈ Set.Ico (0 : ℝ) d.vertices.length)
    (heq : mvCurve d hpos s₁ = mvCurve d hpos s₂)
    (hndp : ¬ mvDoublePoint (mvClosedEdges d.vertices) (mvCurve d hpos s₁)) :
    s₁ = s₂ := by
  have hdecomp : ∀ s ∈ Set.Ico (0 : ℝ) d.vertices.length,
      ∃ (i : Fin d.vertices.length) (t : ℝ), 0 ≤ t ∧ t < 1 ∧ s = (i.val : ℝ) + t ∧
        mvCurve d hpos s = mvInterpolate (mvEdgeAt d.vertices hpos i) t := by
    intro s hs
    have hfl0 : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs.1
    have hfln : (Int.floor s).toNat < d.vertices.length := by
      have : (Int.floor s : ℝ) < d.vertices.length := lt_of_le_of_lt (Int.floor_le s) hs.2
      have h1 : Int.floor s < (d.vertices.length : ℤ) := by exact_mod_cast this
      omega
    let i : Fin d.vertices.length := ⟨(Int.floor s).toNat, hfln⟩
    let t : ℝ := s - Int.floor s
    have ht0 : 0 ≤ t := sub_nonneg.mpr (Int.floor_le s)
    have ht1 : t < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one s)
    have hs_eq : s = (i.val : ℝ) + t := by
      have : (i.val : ℝ) = (Int.floor s : ℝ) := by
        dsimp [i]; exact_mod_cast Int.toNat_of_nonneg hfl0
      rw [this]; exact (Int.floor_add_fract s).symm
    exact ⟨i, t, ht0, ht1, hs_eq, by rw [hs_eq, mvCurve_on_edge d hpos i ht0 ht1]⟩
  obtain ⟨i₁, t₁, ht1_0, ht1_1, rfl, h1⟩ := hdecomp s₁ hs1
  obtain ⟨i₂, t₂, ht2_0, ht2_1, rfl, h2⟩ := hdecomp s₂ hs2
  rw [h1, h2] at heq
  rw [h1] at hndp
  by_cases hi : i₁ = i₂
  · subst hi
    have ht := mvInterpolate_inj (mvEdgeAt_ne d.vertices hd.1 hd.2.1 i₁) heq
    rw [ht]
  · exfalso
    have hmem1 : mvEdgeAt d.vertices hpos i₁ ∈ mvClosedEdges d.vertices := by
      rw [mvClosedEdges_eq_map d.vertices hpos]; exact List.mem_map.mpr ⟨i₁, List.mem_finRange i₁, rfl⟩
    have hmem2 : mvEdgeAt d.vertices hpos i₂ ∈ mvClosedEdges d.vertices := by
      rw [mvClosedEdges_eq_map d.vertices hpos]; exact List.mem_map.mpr ⟨i₂, List.mem_finRange i₂, rfl⟩
    have hene : mvEdgeAt d.vertices hpos i₁ ≠ mvEdgeAt d.vertices hpos i₂ :=
      fun h => hi (mvEdgeAt_inj d.vertices hpos hd.2.1 h)
    rcases eq_or_lt_of_le ht1_0 with rfl | ht1_pos
    · have hp1 : mvInterpolate (mvEdgeAt d.vertices hpos i₁) 0 = d.vertices[i₁] := by
        unfold mvInterpolate mvEdgeAt; exact Prod.ext (by ring) (by ring)
      rw [hp1] at heq
      rcases eq_or_lt_of_le ht2_0 with rfl | ht2_pos
      · have hp2 : mvInterpolate (mvEdgeAt d.vertices hpos i₂) 0 = d.vertices[i₂] := by
          unfold mvInterpolate mvEdgeAt; exact Prod.ext (by ring) (by ring)
        rw [hp2] at heq
        exact hi (Fin.ext ((List.Nodup.getElem_inj_iff hd.2.1).mp heq))
      · exact hd.2.2.1 d.vertices[i₁] (List.getElem_mem _) _ hmem2 ⟨t₂, ht2_pos, ht2_1, heq.symm⟩
    · rcases eq_or_lt_of_le ht2_0 with rfl | ht2_pos
      · have hp2 : mvInterpolate (mvEdgeAt d.vertices hpos i₂) 0 = d.vertices[i₂] := by
          unfold mvInterpolate mvEdgeAt; exact Prod.ext (by ring) (by ring)
        rw [hp2] at heq
        exact hd.2.2.1 d.vertices[i₂] (List.getElem_mem _) _ hmem1 ⟨t₁, ht1_pos, ht1_1, heq⟩
      · exact hndp ⟨_, hmem1, _, hmem2, hene, ⟨t₁, ht1_pos, ht1_1, rfl⟩, ⟨t₂, ht2_pos, ht2_1, heq.symm⟩⟩

-- ============================================================
-- Stage 3c2: Sorted passages, open arcs, 4-Quadrant IVT isotopy
--            invariance, and the final disproof
-- ============================================================

private noncomputable def mvPassSet (d : MVDiagram) (hd : d.Valid) : Finset ℝ :=
  (mvCrossings d).biUnion fun p =>
    if hp : mvDoublePoint (mvClosedEdges d.vertices) p then
      let h := valid_doublePoint_passages hd hp
      let a₁ := Classical.choose h
      let a₂ := Classical.choose (Classical.choose_spec h)
      {(a₁.1.val : ℝ) + a₁.2, (a₂.1.val : ℝ) + a₂.2}
    else ∅

private lemma mem_mvPassSet_iff {d : MVDiagram} (hd : d.Valid) (s : ℝ) :
    s ∈ mvPassSet d hd ↔
      s ∈ Set.Ico (0 : ℝ) d.vertices.length ∧
      mvDoublePoint (mvClosedEdges d.vertices) (mvCurve d (by have := hd.1; omega) s) := by
  have hpos : 0 < d.vertices.length := by have := hd.1; omega
  unfold mvPassSet
  simp only [Finset.mem_biUnion, mem_mvCrossings_iff hd]
  constructor
  · rintro ⟨p, hp, hs⟩
    rw [dif_pos hp] at hs
    set h := valid_doublePoint_passages hd hp
    set a₁ := Classical.choose h
    set a₂ := Classical.choose (Classical.choose_spec h)
    have hspec := Classical.choose_spec (Classical.choose_spec h)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · have ha1 := (hspec.2 a₁).mpr (Or.inl rfl)
      refine ⟨⟨by have := ha1.1; positivity, by
        have : (a₁.1.val : ℝ) + 1 ≤ d.vertices.length := by exact_mod_cast a₁.1.isLt
        linarith [ha1.2.1]⟩, ?_⟩
      rw [mvCurve_on_edge d hpos a₁.1 (le_of_lt ha1.1) ha1.2.1, ha1.2.2]; exact hp
    · have ha2 := (hspec.2 a₂).mpr (Or.inr rfl)
      refine ⟨⟨by have := ha2.1; positivity, by
        have : (a₂.1.val : ℝ) + 1 ≤ d.vertices.length := by exact_mod_cast a₂.1.isLt
        linarith [ha2.2.1]⟩, ?_⟩
      rw [mvCurve_on_edge d hpos a₂.1 (le_of_lt ha2.1) ha2.2.1, ha2.2.2]; exact hp
  · rintro ⟨hs_ico, hdp⟩
    refine ⟨mvCurve d hpos s, hdp, ?_⟩
    rw [dif_pos hdp]
    set h := valid_doublePoint_passages hd hdp
    set a₁ := Classical.choose h
    set a₂ := Classical.choose (Classical.choose_spec h)
    have hspec := Classical.choose_spec (Classical.choose_spec h)
    have hfl0 : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs_ico.1
    have hfln : (Int.floor s).toNat < d.vertices.length := by
      have : (Int.floor s : ℝ) < d.vertices.length := lt_of_le_of_lt (Int.floor_le s) hs_ico.2
      have h1 : Int.floor s < (d.vertices.length : ℤ) := by exact_mod_cast this
      omega
    let i : Fin d.vertices.length := ⟨(Int.floor s).toNat, hfln⟩
    let t : ℝ := s - Int.floor s
    have ht0 : 0 ≤ t := sub_nonneg.mpr (Int.floor_le s)
    have ht1 : t < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one s)
    have hs_eq : s = (i.val : ℝ) + t := by
      have : (i.val : ℝ) = (Int.floor s : ℝ) := by dsimp [i]; exact_mod_cast Int.toNat_of_nonneg hfl0
      rw [this]; exact (Int.floor_add_fract s).symm
    have hcur : mvCurve d hpos s = mvInterpolate (mvEdgeAt d.vertices hpos i) t := by
      rw [hs_eq, mvCurve_on_edge d hpos i ht0 ht1]
    have ht_pos : 0 < t := by
      rcases eq_or_lt_of_le ht0 with ht0' | ht_pos
      · exfalso
        have hv : mvCurve d hpos s = d.vertices[i] := by
          rw [hcur, ← ht0']; unfold mvInterpolate mvEdgeAt; exact Prod.ext (by simp) (by simp)
        rcases hdp with ⟨e1, he1, _, _, _, hi1, _⟩
        rw [hv] at hi1
        exact hd.2.2.1 d.vertices[i] (List.getElem_mem _) e1 he1 hi1
      · exact ht_pos
    have hpass : isPassage d hpos (mvCurve d hpos s) (i, t) := ⟨ht_pos, ht1, hcur.symm⟩
    rcases (hspec.2 (i, t)).mp hpass with h1 | h2
    · simp only [Finset.mem_insert, Finset.mem_singleton]; left
      exact hs_eq.trans (by rw [← h1])
    · simp only [Finset.mem_insert, Finset.mem_singleton]; right
      exact hs_eq.trans (congrArg (fun a : Fin d.vertices.length × ℝ => (a.1.val : ℝ) + a.2) h2)

private lemma mvPassSet_card {d : MVDiagram} (hd : d.Valid) :
    (mvPassSet d hd).card = 2 * (mvCrossings d).card := by
  have hpos : 0 < d.vertices.length := by have := hd.1; omega
  unfold mvPassSet
  rw [Finset.card_biUnion]
  · calc
      ∑ p ∈ mvCrossings d, (if hp : mvDoublePoint (mvClosedEdges d.vertices) p then
          let h := valid_doublePoint_passages hd hp
          let a₁ := Classical.choose h
          let a₂ := Classical.choose (Classical.choose_spec h)
          ({(a₁.1.val : ℝ) + a₁.2, (a₂.1.val : ℝ) + a₂.2} : Finset ℝ) else ∅).card
        = ∑ _p ∈ mvCrossings d, 2 := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hdp : mvDoublePoint (mvClosedEdges d.vertices) p := (mem_mvCrossings_iff hd p).mp hp
            rw [dif_pos hdp]
            set h := valid_doublePoint_passages hd hdp
            set a₁ := Classical.choose h
            set a₂ := Classical.choose (Classical.choose_spec h)
            have hspec := Classical.choose_spec (Classical.choose_spec h)
            have ha1 := (hspec.2 a₁).mpr (Or.inl rfl)
            have ha2 := (hspec.2 a₂).mpr (Or.inr rfl)
            have hlt : (a₁.1.val : ℝ) + a₁.2 < (a₂.1.val : ℝ) + a₂.2 := by
              rcases hspec.1 with hlt1 | ⟨heq1, hlt2⟩
              · have : (a₁.1.val : ℝ) + 1 ≤ (a₂.1.val : ℝ) := by exact_mod_cast hlt1
                linarith [ha1.2.1, ha2.1]
              · rw [heq1]; linarith
            exact Finset.card_pair (ne_of_lt hlt)
      _ = 2 * (mvCrossings d).card := by simp [mul_comm]
  · intro p₁ hp₁ p₂ hp₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    have hdp1 := (mem_mvCrossings_iff hd p₁).mp hp₁
    have hdp2 := (mem_mvCrossings_iff hd p₂).mp hp₂
    dsimp only at hs1 hs2; rw [dif_pos hdp1] at hs1; rw [dif_pos hdp2] at hs2
    set h1 := valid_doublePoint_passages hd hdp1
    set a₁ := Classical.choose h1; set a₂ := Classical.choose (Classical.choose_spec h1)
    have hspec1 := Classical.choose_spec (Classical.choose_spec h1)
    set h2 := valid_doublePoint_passages hd hdp2
    set b₁ := Classical.choose h2; set b₂ := Classical.choose (Classical.choose_spec h2)
    have hspec2 := Classical.choose_spec (Classical.choose_spec h2)
    have hcur1 : mvCurve d hpos s = p₁ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs1
      rcases hs1 with rfl | rfl
      · have ha := (hspec1.2 a₁).mpr (Or.inl rfl)
        rw [mvCurve_on_edge d hpos a₁.1 (le_of_lt ha.1) ha.2.1, ha.2.2]
      · have ha := (hspec1.2 a₂).mpr (Or.inr rfl)
        rw [mvCurve_on_edge d hpos a₂.1 (le_of_lt ha.1) ha.2.1, ha.2.2]
    have hcur2 : mvCurve d hpos s = p₂ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs2
      rcases hs2 with rfl | rfl
      · have hb := (hspec2.2 b₁).mpr (Or.inl rfl)
        rw [mvCurve_on_edge d hpos b₁.1 (le_of_lt hb.1) hb.2.1, hb.2.2]
      · have hb := (hspec2.2 b₂).mpr (Or.inr rfl)
        rw [mvCurve_on_edge d hpos b₂.1 (le_of_lt hb.1) hb.2.1, hb.2.2]
    exact hne (hcur1.symm.trans hcur2)

/-- Open arc j of a valid diagram d with m ≥ 2 sorted passage times S : Fin m ↪o ℝ. -/
private noncomputable def mvArcLo {m : ℕ} (S : Fin m ↪o ℝ) (j : Fin m) : ℝ := S j

private noncomputable def mvArcHi {m : ℕ} (hm : 0 < m) (n : ℕ) (S : Fin m ↪o ℝ) (j : Fin m) : ℝ :=
  if h : j.val + 1 < m then S ⟨j.val + 1, h⟩ else S ⟨0, hm⟩ + (n : ℝ)

private noncomputable def mvArcSet (d : MVDiagram) (hpos : 0 < d.vertices.length)
    {m : ℕ} (hm : 0 < m) (S : Fin m ↪o ℝ) (j : Fin m) : Set MVPlane :=
  mvCurve d hpos '' Set.Ioo (mvArcLo S j) (mvArcHi hm d.vertices.length S j)

/-- Helper: if a valid diagram has ≤ 1 crossings, mvInvariant d = 0. -/
private lemma mvInvariant_eq_zero_of_card_le_one {d : MVDiagram} (h : (mvCrossings d).card ≤ 1) :
    mvInvariant d = 0 := by
  unfold mvInvariant
  apply Finset.sum_eq_zero
  intro p hp
  apply Finset.sum_eq_zero
  intro q hq
  simp only [Finset.mem_filter] at hp hq
  have hpq : p ≠ q := fun heq => by rw [heq, hq.2] at hp; exact absurd hp.2 (by decide)
  have h2 : 2 ≤ (mvCrossings d).card := by
    have hsub : ({p, q} : Finset MVPlane) ⊆ mvCrossings d := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hp.1
      · exact hq.1
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hpq] at this
    exact this
  omega

/-- Local separation: for a valid diagram d and double point p on edges e₁ ≠ e₂,
there is δ > 0 such that Metric.ball p δ ∩ mvTrace (mvClosedEdges d.vertices) ⊆ mvTrace [e₁, e₂]. -/
private lemma valid_local_ball_two_edges {d : MVDiagram} (hd : d.Valid)
    {p : MVPlane} {e₁ e₂ : MVEdge}
    (he1 : e₁ ∈ mvClosedEdges d.vertices) (he2 : e₂ ∈ mvClosedEdges d.vertices)
    (hne : e₁ ≠ e₂) (hp1 : mvInterior e₁ p) (hp2 : mvInterior e₂ p) :
    ∃ δ > 0, ∀ x ∈ Metric.ball p δ, x ∈ mvTrace (mvClosedEdges d.vertices) →
      (∃ t : ℝ, 0 < t ∧ t < 1 ∧ mvInterpolate e₁ t = x) ∨
      (∃ t : ℝ, 0 < t ∧ t < 1 ∧ mvInterpolate e₂ t = x) := by
  have hseg_closed : ∀ e : MVEdge, IsClosed (mvInterpolate e '' Set.Icc (0 : ℝ) 1) := fun e =>
    (isCompact_Icc.image (by unfold mvInterpolate; fun_prop : Continuous (mvInterpolate e))).isClosed
  -- For every edge g ≠ e₁, e₂, p ∉ mvInterpolate g '' [0, 1]
  have hnot_other : ∀ g ∈ mvClosedEdges d.vertices, g ≠ e₁ → g ≠ e₂ →
      p ∉ mvInterpolate g '' Set.Icc (0 : ℝ) 1 := by
    intro g hg hg1 hg2 ⟨t, ⟨ht0, ht1⟩, htp⟩
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · have hpv : g.1 = p := by
        rw [← htp]; unfold mvInterpolate; exact Prod.ext (by ring) (by ring)
      have hv_mem : g.1 ∈ d.vertices := by
        have hpos : 0 < d.vertices.length := by have := hd.1; omega
        rw [mvClosedEdges_eq_map d.vertices hpos] at hg
        rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
        exact List.getElem_mem _
      rw [hpv] at hv_mem
      exact hd.2.2.1 p hv_mem e₁ he1 hp1
    · rcases eq_or_lt_of_le ht1 with rfl | ht1'
      · have hpv : g.2 = p := by
          rw [← htp]; unfold mvInterpolate; exact Prod.ext (by ring) (by ring)
        have hv_mem : g.2 ∈ d.vertices := by
          have hpos : 0 < d.vertices.length := by have := hd.1; omega
          rw [mvClosedEdges_eq_map d.vertices hpos] at hg
          rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
          exact List.getElem_mem _
        rw [hpv] at hv_mem
        exact hd.2.2.1 p hv_mem e₁ he1 hp1
      · rcases (hd.2.2.2.1 e₁ he1 e₂ he2 hne p hp1 hp2).2 g hg ⟨t, ht0', ht1', htp⟩ with rfl | rfl
        · exact hg1 rfl
        · exact hg2 rfl
  -- Also p is not an endpoint of e₁ or e₂
  have hp_not_vert : ∀ v ∈ d.vertices, p ≠ v := fun v hv heq =>
    hd.2.2.1 v hv e₁ he1 (heq ▸ hp1)
  have he_ends : ∀ e ∈ mvClosedEdges d.vertices, e.1 ∈ d.vertices ∧ e.2 ∈ d.vertices := by
    intro e he
    have hpos : 0 < d.vertices.length := by have := hd.1; omega
    rw [mvClosedEdges_eq_map d.vertices hpos] at he
    rcases List.mem_map.mp he with ⟨i, _, rfl⟩
    exact ⟨List.getElem_mem _, List.getElem_mem _⟩
  let badSet : Set MVPlane :=
    (⋃ g ∈ (mvClosedEdges d.vertices).filter (fun g => g ≠ e₁ ∧ g ≠ e₂),
      mvInterpolate g '' Set.Icc (0 : ℝ) 1) ∪
    (⋃ v ∈ d.vertices, ({v} : Set MVPlane))
  have hbad_closed : IsClosed badSet := by
    refine IsClosed.union ?_ ?_
    · exact Set.Finite.isClosed_biUnion (List.finite_toSet _) fun g _ => hseg_closed g
    · exact Set.Finite.isClosed_biUnion (List.finite_toSet _) fun _ _ => isClosed_singleton
  have hp_not_bad : p ∉ badSet := by
    rintro (h1 | h2)
    · simp only [Set.mem_iUnion, List.mem_filter, decide_eq_true_eq] at h1
      rcases h1 with ⟨g, ⟨hg, hg1, hg2⟩, hgp⟩
      exact hnot_other g hg hg1 hg2 hgp
    · simp only [Set.mem_iUnion, Set.mem_singleton_iff] at h2
      rcases h2 with ⟨v, hv, hvp⟩
      exact hp_not_vert v hv hvp
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hbad_closed.isOpen_compl p hp_not_bad
  refine ⟨δ, hδ_pos, fun x hx htr => ?_⟩
  have hx_not_bad : x ∉ badSet := hball hx
  rcases htr with ⟨g, hg, t, ht0, ht1, rfl⟩
  have hg12 : g = e₁ ∨ g = e₂ := by
    by_contra hne12
    push Not at hne12
    apply hx_not_bad
    left
    simp only [Set.mem_iUnion, List.mem_filter, decide_eq_true_eq]
    exact ⟨g, ⟨hg, hne12.1, hne12.2⟩, ⟨t, ⟨ht0, ht1⟩, rfl⟩⟩
  have ht0' : 0 < t := by
    rcases eq_or_lt_of_le ht0 with rfl | h
    · exfalso; apply hx_not_bad; right
      simp only [Set.mem_iUnion, Set.mem_singleton_iff]
      refine ⟨g.1, (he_ends g hg).1, ?_⟩
      unfold mvInterpolate; exact Prod.ext (by ring) (by ring)
    · exact h
  have ht1' : t < 1 := by
    rcases eq_or_lt_of_le ht1 with rfl | h
    · exfalso; apply hx_not_bad; right
      simp only [Set.mem_iUnion, Set.mem_singleton_iff]
      refine ⟨g.2, (he_ends g hg).2, ?_⟩
      unfold mvInterpolate; exact Prod.ext (by ring) (by ring)
    · exact h
  rcases hg12 with rfl | rfl
  · exact Or.inl ⟨t, ht0', ht1', rfl⟩
  · exact Or.inr ⟨t, ht0', ht1', rfl⟩

-- ============================================================
-- Stage 3d: mvArcSet decomposition, isotopy invariance, and
--           the final disproof
-- ============================================================

private lemma mvArcLo_lt_mvArcHi {d : MVDiagram} (hd : d.Valid)
    {m : ℕ} (hm : 0 < m) (S : Fin m ↪o ℝ)
    (hS : ∀ j, S j ∈ mvPassSet d hd) (j : Fin m) :
    mvArcLo S j < mvArcHi hm d.vertices.length S j := by
  unfold mvArcLo mvArcHi
  split_ifs with hlt
  · exact S.strictMono (by show j.val < j.val + 1; omega)
  · have h0 := ((mem_mvPassSet_iff hd (S ⟨0, hm⟩)).mp (hS ⟨0, hm⟩)).1
    have hj := ((mem_mvPassSet_iff hd (S j)).mp (hS j)).1
    linarith [h0.1, hj.2]

private lemma mvArcSet_connected {d : MVDiagram} (hd : d.Valid)
    (hpos : 0 < d.vertices.length) {m : ℕ} (hm : 0 < m) (S : Fin m ↪o ℝ)
    (hS : ∀ j, S j ∈ mvPassSet d hd) (j : Fin m) :
    IsConnected (mvArcSet d hpos hm S j) :=
  (isConnected_Ioo (mvArcLo_lt_mvArcHi hd hm S hS j)).image _
    (mvCurve_continuous d hpos).continuousOn

private lemma mvArcSet_subset_diff {d : MVDiagram} (hd : d.Valid)
    (hpos : 0 < d.vertices.length) {m : ℕ} (hm : 0 < m) (S : Fin m ↪o ℝ)
    (hS_range : Set.range S = (mvPassSet d hd : Set ℝ)) (j : Fin m) :
    mvArcSet d hpos hm S j ⊆
      mvTrace (mvClosedEdges d.vertices) \ {p | mvDoublePoint (mvClosedEdges d.vertices) p} := by
  rintro x ⟨s, ⟨hs1, hs2⟩, rfl⟩
  refine ⟨mvCurve_mem_trace d hpos s, fun hdp => ?_⟩
  have hS_mem : ∀ k, S k ∈ mvPassSet d hd := fun k => by
    have : S k ∈ Set.range S := ⟨k, rfl⟩
    rw [hS_range] at this; exact this
  have h0_ico := ((mem_mvPassSet_iff hd (S ⟨0, hm⟩)).mp (hS_mem ⟨0, hm⟩)).1
  have hj_ico := ((mem_mvPassSet_iff hd (S j)).mp (hS_mem j)).1
  unfold mvArcLo at hs1; unfold mvArcHi at hs2
  split_ifs at hs2 with hlt
  · have hnext_ico := ((mem_mvPassSet_iff hd (S ⟨j.val + 1, hlt⟩)).mp (hS_mem ⟨j.val + 1, hlt⟩)).1
    have hs_ico : s ∈ Set.Ico (0 : ℝ) d.vertices.length := ⟨by linarith [hj_ico.1], by linarith [hnext_ico.2]⟩
    have hs_in : s ∈ (mvPassSet d hd : Set ℝ) := (mem_mvPassSet_iff hd s).mpr ⟨hs_ico, hdp⟩
    rw [← hS_range] at hs_in
    rcases hs_in with ⟨k, rfl⟩
    have h1 : j < k := S.lt_iff_lt.mp hs1
    have h2 : k < ⟨j.val + 1, hlt⟩ := S.lt_iff_lt.mp hs2
    have h1' : j.val < k.val := h1
    have h2' : k.val < j.val + 1 := h2
    omega
  · by_cases hlt_n : s < (d.vertices.length : ℝ)
    · have hs_ico : s ∈ Set.Ico (0 : ℝ) d.vertices.length := ⟨by linarith [hj_ico.1], hlt_n⟩
      have hs_in : s ∈ (mvPassSet d hd : Set ℝ) := (mem_mvPassSet_iff hd s).mpr ⟨hs_ico, hdp⟩
      rw [← hS_range] at hs_in
      rcases hs_in with ⟨k, rfl⟩
      have h1 : j < k := S.lt_iff_lt.mp hs1
      have h1' : j.val < k.val := h1
      have hk := k.isLt
      omega
    · have hge_n : (d.vertices.length : ℝ) ≤ s := not_lt.mp hlt_n
      let s' := s - (d.vertices.length : ℝ)
      have hs'_ico : s' ∈ Set.Ico (0 : ℝ) d.vertices.length :=
        ⟨by linarith, by linarith [h0_ico.2]⟩
      have hcur' : mvCurve d hpos s' = mvCurve d hpos s := by
        have := mvCurve_add_n d hpos s'
        simpa [s'] using this.symm
      have hs'_in : s' ∈ (mvPassSet d hd : Set ℝ) := (mem_mvPassSet_iff hd s').mpr ⟨hs'_ico, by rwa [hcur']⟩
      rw [← hS_range] at hs'_in
      rcases hs'_in with ⟨k, hk⟩
      have hlt0 : S k < S ⟨0, hm⟩ := by dsimp [s'] at hk; linarith
      have hk0 : k < ⟨0, hm⟩ := S.lt_iff_lt.mp hlt0
      exact Nat.not_lt_zero k.val hk0

private lemma mvArcSet_disjoint {d : MVDiagram} (hd : d.Valid)
    (hpos : 0 < d.vertices.length) {m : ℕ} (hm : 0 < m) (S : Fin m ↪o ℝ)
    (hS_range : Set.range S = (mvPassSet d hd : Set ℝ)) {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂) :
    Disjoint (mvArcSet d hpos hm S j₁) (mvArcSet d hpos hm S j₂) := by
  rw [Set.disjoint_left]
  rintro x ⟨s₁, hs1, rfl⟩ ⟨s₂, hs2, hseq⟩
  have hS_mem : ∀ k, S k ∈ mvPassSet d hd := fun k => by
    have : S k ∈ Set.range S := ⟨k, rfl⟩; rw [hS_range] at this; exact this
  have hndp : ¬ mvDoublePoint (mvClosedEdges d.vertices) (mvCurve d hpos s₁) :=
    (mvArcSet_subset_diff hd hpos hm S hS_range j₁ ⟨s₁, hs1, rfl⟩).2
  -- Reduce s₁, s₂ modulo n to [0, n)
  have hred : ∀ (j : Fin m) (s : ℝ), s ∈ Set.Ioo (mvArcLo S j) (mvArcHi hm d.vertices.length S j) →
      ∃ s' ∈ Set.Ico (0 : ℝ) d.vertices.length, mvCurve d hpos s' = mvCurve d hpos s ∧
        ((∃ hlt : j.val + 1 < m, S j < s' ∧ s' < S ⟨j.val + 1, hlt⟩) ∨
         (j.val + 1 = m ∧ (S j < s' ∨ s' < S ⟨0, hm⟩))) := by
    intro j s hs
    have h0 := ((mem_mvPassSet_iff hd (S ⟨0, hm⟩)).mp (hS_mem ⟨0, hm⟩)).1
    have hj := ((mem_mvPassSet_iff hd (S j)).mp (hS_mem j)).1
    unfold mvArcLo mvArcHi at hs
    split_ifs at hs with hlt
    · have hnext := ((mem_mvPassSet_iff hd (S ⟨j.val + 1, hlt⟩)).mp (hS_mem ⟨j.val + 1, hlt⟩)).1
      exact ⟨s, ⟨by linarith [hj.1, hs.1], by linarith [hnext.2, hs.2]⟩, rfl, Or.inl ⟨hlt, hs.1, hs.2⟩⟩
    · have hjlast : j.val + 1 = m := by have := j.isLt; omega
      by_cases hlt_n : s < (d.vertices.length : ℝ)
      · exact ⟨s, ⟨by linarith [hj.1, hs.1], hlt_n⟩, rfl, Or.inr ⟨hjlast, Or.inl hs.1⟩⟩
      · exact ⟨s - d.vertices.length, ⟨by linarith, by linarith [h0.2, hs.2]⟩,
          by have := mvCurve_add_n d hpos (s - d.vertices.length); simpa using this.symm,
          Or.inr ⟨hjlast, Or.inr (by linarith [hs.2])⟩⟩
  obtain ⟨s₁', hs1'_ico, hcur1, hcase1⟩ := hred j₁ s₁ hs1
  obtain ⟨s₂', hs2'_ico, hcur2, hcase2⟩ := hred j₂ s₂ hs2
  have hs'_eq : s₁' = s₂' :=
    mvCurve_inj_off_dp hd hpos hs1'_ico hs2'_ico (hcur1.trans (hseq.symm.trans hcur2.symm))
      (by rwa [hcur1])
  subst hs'_eq
  have hmono : ∀ a b : Fin m, a ≤ b → S a ≤ S b := fun a b h => S.monotone h
  rcases hcase1 with ⟨hlt1, h1a, h1b⟩ | ⟨hl1, h1a | h1b⟩ <;>
    rcases hcase2 with ⟨hlt2, h2a, h2b⟩ | ⟨hl2, h2a | h2b⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : S ⟨j₁.val + 1, hlt1⟩ ≤ S j₂ := hmono _ _ (by show j₁.val + 1 ≤ j₂.val; exact hlt)
      linarith
    · have : S ⟨j₂.val + 1, hlt2⟩ ≤ S j₁ := hmono _ _ (by show j₂.val + 1 ≤ j₁.val; exact hgt)
      linarith
  · have : S ⟨j₁.val + 1, hlt1⟩ ≤ S j₂ := hmono _ _ (by show j₁.val + 1 ≤ j₂.val; omega)
    linarith
  · have : S ⟨0, hm⟩ ≤ S j₁ := hmono _ _ (Nat.zero_le _)
    linarith
  · have : S ⟨j₂.val + 1, hlt2⟩ ≤ S j₁ := hmono _ _ (by show j₂.val + 1 ≤ j₁.val; omega)
    linarith
  · exact hne (Fin.ext (by omega))
  · exact hne (Fin.ext (by omega))
  · have : S ⟨0, hm⟩ ≤ S j₂ := hmono _ _ (Nat.zero_le _)
    linarith
  · exact hne (Fin.ext (by omega))
  · exact hne (Fin.ext (by omega))

private lemma mvArcSet_cover {d : MVDiagram} (hd : d.Valid)
    (hpos : 0 < d.vertices.length) {m : ℕ} (hm : 0 < m) (S : Fin m ↪o ℝ)
    (hS_range : Set.range S = (mvPassSet d hd : Set ℝ)) :
    (⋃ j : Fin m, mvArcSet d hpos hm S j) =
      mvTrace (mvClosedEdges d.vertices) \ {p | mvDoublePoint (mvClosedEdges d.vertices) p} := by
  ext x
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, hx⟩
    exact mvArcSet_subset_diff hd hpos hm S hS_range j hx
  · rintro ⟨htr, hndp⟩
    obtain ⟨s, hs_ico, rfl⟩ := mvTrace_subset_mvCurve_Ico d hpos htr
    have hs_not : s ∉ Set.range S := by
      rw [hS_range]
      intro hmem
      exact hndp ((mem_mvPassSet_iff hd s).mp hmem).2
    have hne : ∀ j : Fin m, s ≠ S j := fun j heq => hs_not ⟨j, heq.symm⟩
    simp only [Set.mem_iUnion]
    by_cases hlt0 : s < S ⟨0, hm⟩
    · let j : Fin m := ⟨m - 1, by omega⟩
      refine ⟨j, s + d.vertices.length, ⟨?_, ?_⟩, mvCurve_add_n d hpos s⟩
      · unfold mvArcLo
        have hj_mem : S j ∈ mvPassSet d hd := by
          have : S j ∈ Set.range S := ⟨j, rfl⟩; rw [hS_range] at this; exact this
        have hj_ico := ((mem_mvPassSet_iff hd (S j)).mp hj_mem).1
        linarith [hs_ico.1, hj_ico.2]
      · unfold mvArcHi
        have hnot : ¬ j.val + 1 < m := by dsimp [j]; omega
        rw [dif_neg hnot]; linarith
    · have hgt0 : S ⟨0, hm⟩ < s := lt_of_le_of_ne (not_lt.mp hlt0) (hne ⟨0, hm⟩).symm
      -- Take the largest j with S j < s
      let B : Finset (Fin m) := Finset.univ.filter (fun j => S j < s)
      have hB_ne : B.Nonempty := ⟨⟨0, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt0⟩⟩
      let j := B.max' hB_ne
      have hj_lt : S j < s := (Finset.mem_filter.mp (Finset.max'_mem B hB_ne)).2
      refine ⟨j, s, ⟨hj_lt, ?_⟩, rfl⟩
      unfold mvArcHi
      split_ifs with hlt
      · have hnot_mem : (⟨j.val + 1, hlt⟩ : Fin m) ∉ B := fun hmem => by
          have hle := Finset.le_max' B ⟨j.val + 1, hlt⟩ hmem
          have hle' : j.val + 1 ≤ j.val := hle
          omega
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot_mem
        exact lt_of_le_of_ne hnot_mem (hne ⟨j.val + 1, hlt⟩)
      · have h0_mem : S ⟨0, hm⟩ ∈ mvPassSet d hd := by
          have : S ⟨0, hm⟩ ∈ Set.range S := ⟨⟨0, hm⟩, rfl⟩; rw [hS_range] at this; exact this
        have h0_ico := ((mem_mvPassSet_iff hd (S ⟨0, hm⟩)).mp h0_mem).1
        linarith [hs_ico.2, h0_ico.1]

private lemma mvArcSet_isClosed_in_diff {d : MVDiagram} (hd : d.Valid)
    (hpos : 0 < d.vertices.length) {m : ℕ} (hm : 0 < m) (S : Fin m ↪o ℝ)
    (hS_range : Set.range S = (mvPassSet d hd : Set ℝ)) (j : Fin m) :
    ∃ C : Set MVPlane, IsClosed C ∧
      C ∩ (mvTrace (mvClosedEdges d.vertices) \ {p | mvDoublePoint (mvClosedEdges d.vertices) p}) =
        mvArcSet d hpos hm S j := by
  let C := mvCurve d hpos '' Set.Icc (mvArcLo S j) (mvArcHi hm d.vertices.length S j)
  refine ⟨C, (isCompact_Icc.image (mvCurve_continuous d hpos)).isClosed, ?_⟩
  ext x
  constructor
  · rintro ⟨⟨s, ⟨hs1, hs2⟩, rfl⟩, _, hndp⟩
    have hS_mem : ∀ k, S k ∈ mvPassSet d hd := fun k => by
      have : S k ∈ Set.range S := ⟨k, rfl⟩; rw [hS_range] at this; exact this
    have hs1_ne : s ≠ mvArcLo S j := by
      intro h; rw [h] at hndp
      exact hndp ((mem_mvPassSet_iff hd (S j)).mp (hS_mem j)).2
    have hs2_ne : s ≠ mvArcHi hm d.vertices.length S j := by
      intro h; rw [h] at hndp
      unfold mvArcHi at hndp
      split_ifs at hndp with hlt
      · exact hndp ((mem_mvPassSet_iff hd (S ⟨j.val + 1, hlt⟩)).mp (hS_mem ⟨j.val + 1, hlt⟩)).2
      · rw [mvCurve_add_n] at hndp
        exact hndp ((mem_mvPassSet_iff hd (S ⟨0, hm⟩)).mp (hS_mem ⟨0, hm⟩)).2
    exact ⟨s, ⟨lt_of_le_of_ne hs1 hs1_ne.symm, lt_of_le_of_ne hs2 hs2_ne⟩, rfl⟩
  · intro hx
    refine ⟨?_, mvArcSet_subset_diff hd hpos hm S hS_range j hx⟩
    rcases hx with ⟨s, ⟨hs1, hs2⟩, rfl⟩
    exact ⟨s, ⟨le_of_lt hs1, le_of_lt hs2⟩, rfl⟩

/-- Any connected subset of T_d  D_d meeting arc j is contained in arc j. -/
private lemma connected_subset_mvArcSet {d : MVDiagram} (hd : d.Valid)
    (hpos : 0 < d.vertices.length) {m : ℕ} (hm : 0 < m) (S : Fin m ↪o ℝ)
    (hS_range : Set.range S = (mvPassSet d hd : Set ℝ))
    {A : Set MVPlane} (hconn : IsConnected A)
    (hsub : A ⊆ mvTrace (mvClosedEdges d.vertices) \ {p | mvDoublePoint (mvClosedEdges d.vertices) p})
    {j : Fin m} {x : MVPlane} (hxA : x ∈ A) (hxj : x ∈ mvArcSet d hpos hm S j) :
    A ⊆ mvArcSet d hpos hm S j := by
  -- A is covered by two disjoint closed sets: C_j and ⋃_{k ≠ j} C_k
  obtain ⟨Cj, hCj_cl, hCj_eq⟩ := mvArcSet_isClosed_in_diff hd hpos hm S hS_range j
  have hCk : ∀ k : Fin m, ∃ Ck : Set MVPlane, IsClosed Ck ∧
      Ck ∩ (mvTrace (mvClosedEdges d.vertices) \ {p | mvDoublePoint (mvClosedEdges d.vertices) p}) =
        mvArcSet d hpos hm S k :=
    fun k => mvArcSet_isClosed_in_diff hd hpos hm S hS_range k
  let C_other : Set MVPlane := ⋃ k ∈ (Finset.univ.erase j), Classical.choose (hCk k)
  have hCo_cl : IsClosed C_other :=
    Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun k _ => (Classical.choose_spec (hCk k)).1
  have hcover : A ⊆ Cj ∪ C_other := by
    intro y hyA
    have hy_diff := hsub hyA
    rw [← mvArcSet_cover hd hpos hm S hS_range, Set.mem_iUnion] at hy_diff
    rcases hy_diff with ⟨k, hyk⟩
    by_cases hkj : k = j
    · subst hkj; left
      rw [← hCj_eq] at hyk; exact hyk.1
    · right
      simp only [C_other, Set.mem_iUnion, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨k, hkj, ?_⟩
      rw [← (Classical.choose_spec (hCk k)).2] at hyk; exact hyk.1
  have hdisj : A ∩ (Cj ∩ C_other) = ∅ := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hyA hyCj hyCo
    have hyj : y ∈ mvArcSet d hpos hm S j := by rw [← hCj_eq]; exact ⟨hyCj, hsub hyA⟩
    simp only [C_other, Set.mem_iUnion, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hyCo
    rcases hyCo with ⟨k, hkj, hyCk⟩
    have hyk : y ∈ mvArcSet d hpos hm S k := by rw [← (Classical.choose_spec (hCk k)).2]; exact ⟨hyCk, hsub hyA⟩
    exact Set.disjoint_left.mp (mvArcSet_disjoint hd hpos hm S hS_range hkj) hyk hyj
  have hne_j : (A ∩ Cj).Nonempty := ⟨x, hxA, by rw [← hCj_eq] at hxj; exact hxj.1⟩
  have hsub_Cj : A ⊆ Cj := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn.isPreconnected Cj C_other hCj_cl hCo_cl hcover
      hdisj with h1 | h2
    · exact h1
    · exfalso
      obtain ⟨y, hyA, hyCj⟩ := hne_j
      have hyCo := h2 hyA
      have : y ∈ A ∩ (Cj ∩ C_other) := ⟨hyA, hyCj, hyCo⟩
      rw [hdisj] at this; exact this
  intro y hyA
  rw [← hCj_eq]; exact ⟨hsub_Cj hyA, hsub hyA⟩

/-- If x is on the line of edge g (edgeLin g x = 0) and closer to mvInterpolate g u0 than
to either endpoint of g, then x = mvInterpolate g u for some u ∈ (0, 1). -/
private lemma on_line_near_interior {g : MVEdge} {u0 : ℝ} (hu0 : 0 < u0) (hu1 : u0 < 1)
    (hne : g.1 ≠ g.2) {x : MVPlane} (hlin : edgeLin g x = 0)
    (hdist : dist x (mvInterpolate g u0) < min (u0 * dist g.1 g.2) ((1 - u0) * dist g.1 g.2)) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ mvInterpolate g u = x := by
  have hdx_dy : (g.2.1 - g.1.1) ≠ 0 ∨ (g.2.2 - g.1.2) ≠ 0 := by
    by_contra h; push Not at h
    exact hne (Prod.ext (by linarith) (by linarith))
  have hlin' : (g.2.1 - g.1.1) * (x.2 - g.1.2) = (g.2.2 - g.1.2) * (x.1 - g.1.1) := by
    unfold edgeLin at hlin; linarith
  have hex : ∃ u : ℝ, mvInterpolate g u = x := by
    rcases hdx_dy with hdx | hdy
    · refine ⟨(x.1 - g.1.1) / (g.2.1 - g.1.1), Prod.ext ?_ ?_⟩
      · unfold mvInterpolate; dsimp; field_simp [hdx]; ring
      · unfold mvInterpolate; dsimp; field_simp [hdx]; linarith
    · refine ⟨(x.2 - g.1.2) / (g.2.2 - g.1.2), Prod.ext ?_ ?_⟩
      · unfold mvInterpolate; dsimp; field_simp [hdy]; linarith
      · unfold mvInterpolate; dsimp; field_simp [hdy]; ring
  rcases hex with ⟨u, rfl⟩
  have hdist_eq : dist (mvInterpolate g u) (mvInterpolate g u0) = |u - u0| * dist g.1 g.2 := by
    rw [Prod.dist_eq, Prod.dist_eq]
    unfold mvInterpolate
    simp only [Real.dist_eq]
    have h1 : (1 - u) * g.1.1 + u * g.2.1 - ((1 - u0) * g.1.1 + u0 * g.2.1) = -(u - u0) * (g.1.1 - g.2.1) := by ring
    have h2 : (1 - u) * g.1.2 + u * g.2.2 - ((1 - u0) * g.1.2 + u0 * g.2.2) = -(u - u0) * (g.1.2 - g.2.2) := by ring
    rw [h1, h2, abs_mul, abs_mul, abs_neg, mul_max_of_nonneg _ _ (abs_nonneg _)]
  rw [hdist_eq] at hdist
  have hdp : 0 < dist g.1 g.2 := dist_pos.mpr hne
  have h1 : |u - u0| * dist g.1 g.2 < u0 * dist g.1 g.2 := lt_of_lt_of_le hdist (min_le_left _ _)
  have h2 : |u - u0| * dist g.1 g.2 < (1 - u0) * dist g.1 g.2 := lt_of_lt_of_le hdist (min_le_right _ _)
  have h1' : |u - u0| < u0 := (mul_lt_mul_iff_left₀ hdp).mp h1
  have h2' : |u - u0| < 1 - u0 := (mul_lt_mul_iff_left₀ hdp).mp h2
  rw [abs_lt] at h1' h2'
  exact ⟨u, by linarith, by linarith, rfl⟩

private lemma mv_sign_pres_on_Icc {s : ℝ} (hs : s ≤ 1) (φ ψ : ℝ → ℝ)
    (hφ : ContinuousOn φ (Set.Icc s 1)) (hψ : ContinuousOn ψ (Set.Icc s 1))
    (hboth : ∀ r ∈ Set.Icc s 1, (φ r = 0 ∧ ψ r ≠ 0) ∨ (ψ r = 0 ∧ φ r ≠ 0))
    (hψ1 : ψ 1 ≠ 0) : φ s = 0 ∧ 0 < ψ s * ψ 1 := by
  have hψ_nz : ∀ r ∈ Set.Icc s 1, ψ r ≠ 0 := by
    let A := {r : ℝ | φ r = 0}
    let B := {r : ℝ | ψ r = 0}
    have hA_cl : IsClosed (Set.Icc s 1 ∩ A) :=
      hφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hB_cl : IsClosed (Set.Icc s 1 ∩ B) :=
      hψ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hcov : Set.Icc s 1 ⊆ (Set.Icc s 1 ∩ A) ∪ (Set.Icc s 1 ∩ B) := by
      intro r hr; rcases hboth r hr with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Or.inl ⟨hr, h1⟩
      · exact Or.inr ⟨hr, h2⟩
    have hdisjAB : Set.Icc s 1 ∩ ((Set.Icc s 1 ∩ A) ∩ (Set.Icc s 1 ∩ B)) = ∅ := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hr, ⟨_, h1⟩, ⟨_, h2⟩⟩
      rcases hboth r hr with ⟨_, hne⟩ | ⟨_, hne⟩
      · exact hne h2
      · exact hne h1
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_Icc _ _ hA_cl hB_cl hcov hdisjAB with hsubA | hsubB
    · intro r hr; rcases hboth r hr with ⟨_, hne⟩ | ⟨_, hne⟩
      · exact hne
      · exact absurd (hsubA hr).2 hne
    · exfalso; exact hψ1 (hsubB ⟨hs, le_refl 1⟩).2
  have hφs : φ s = 0 := (hboth s ⟨le_refl s, hs⟩).resolve_right (fun h => hψ_nz s ⟨le_refl s, hs⟩ h.1) |>.1
  refine ⟨hφs, ?_⟩
  by_contra hle; push Not at hle
  have hneg : ψ s * ψ 1 < 0 := lt_of_le_of_ne hle (mul_ne_zero (hψ_nz s ⟨le_refl s, hs⟩) hψ1)
  rcases lt_or_gt_of_ne (hψ_nz s ⟨le_refl s, hs⟩) with hs_neg | hs_pos
  · have h1_pos : 0 < ψ 1 := by nlinarith
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hs hψ ⟨le_of_lt hs_neg, le_of_lt h1_pos⟩
    exact hψ_nz r hr hr0
  · have h1_neg : ψ 1 < 0 := by nlinarith
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hs hψ ⟨le_of_lt h1_neg, le_of_lt hs_pos⟩
    exact hψ_nz r hr hr0

private lemma mv_step_arc {m : ℕ} (hm0 : 0 < m)
    (x : MVDiagram) (hx : x.Valid) (hxpos : 0 < x.vertices.length)
    (S : Fin m ↪o ℝ) (hS_range : Set.range S = (mvPassSet x hx : Set ℝ)) (idx : Fin m) :
    ∃ r > 0,
      (∀ s, 0 < s → s ≤ r → mvCurve x hxpos (S idx + s) ∈ mvArcSet x hxpos hm0 S idx) ∧
      (∀ s, 0 < s → s ≤ r → mvCurve x hxpos (S idx - s) ∈
        mvArcSet x hxpos hm0 S ⟨(idx.val + m - 1) % m, Nat.mod_lt _ hm0⟩) := by
  have hS_mem : ∀ i, S i ∈ mvPassSet x hx := fun i => by
    have : S i ∈ Set.range S := ⟨i, rfl⟩; rw [hS_range] at this; exact this
  let prev : Fin m := ⟨(idx.val + m - 1) % m, Nat.mod_lt _ hm0⟩
  have hhi_gt : S idx < mvArcHi hm0 x.vertices.length S idx := mvArcLo_lt_mvArcHi hx hm0 S hS_mem idx
  have hlo_lt : mvArcLo S prev < (if idx.val = 0 then S idx + x.vertices.length else S idx) := by
    unfold mvArcLo
    by_cases h0 : idx.val = 0
    · rw [if_pos h0]
      have hprev_ico := ((mem_mvPassSet_iff hx (S prev)).mp (hS_mem prev)).1
      have hidx_ico := ((mem_mvPassSet_iff hx (S idx)).mp (hS_mem idx)).1
      linarith [hprev_ico.2, hidx_ico.1]
    · rw [if_neg h0]
      apply S.strictMono
      show (idx.val + m - 1) % m < idx.val
      have hsub : idx.val + m - 1 = (idx.val - 1) + m := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := idx.isLt; omega)]
      omega
  let r := min ((mvArcHi hm0 x.vertices.length S idx - S idx) / 2)
               (((if idx.val = 0 then S idx + x.vertices.length else S idx) - mvArcLo S prev) / 2)
  refine ⟨r, lt_min (by linarith) (by linarith), fun s hs0 hsr => ?_, fun s hs0 hsr => ?_⟩
  · have hle := min_le_left ((mvArcHi hm0 x.vertices.length S idx - S idx) / 2)
      (((if idx.val = 0 then S idx + x.vertices.length else S idx) - mvArcLo S prev) / 2)
    refine ⟨S idx + s, ⟨by unfold mvArcLo; linarith, by linarith⟩, rfl⟩
  · by_cases h0 : idx.val = 0
    · have hprev_val : prev.val = m - 1 := by dsimp [prev]; rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
      refine ⟨S idx + x.vertices.length - s, ⟨?_, ?_⟩, ?_⟩
      · have hle : r ≤ ((if idx.val = 0 then S idx + x.vertices.length else S idx) - mvArcLo S prev) / 2 := min_le_right _ _
        rw [if_pos h0] at hle hlo_lt; linarith
      · unfold mvArcHi
        have hnot : ¬ prev.val + 1 < m := by omega
        rw [dif_neg hnot]
        have hidx0 : idx = ⟨0, hm0⟩ := Fin.ext h0
        rw [hidx0]; linarith
      · have := mvCurve_add_n x hxpos (S idx - s)
        have heq : S idx - s + x.vertices.length = S idx + x.vertices.length - s := by ring
        rw [heq] at this; exact this
    · have hprev_val : prev.val = idx.val - 1 := by
        dsimp [prev]
        have hsub : idx.val + m - 1 = (idx.val - 1) + m := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := idx.isLt; omega)]
      refine ⟨S idx - s, ⟨?_, ?_⟩, rfl⟩
      · have hle : r ≤ ((if idx.val = 0 then S idx + x.vertices.length else S idx) - mvArcLo S prev) / 2 := min_le_right _ _
        rw [if_neg h0] at hle hlo_lt; linarith
      · unfold mvArcHi
        have hlt : prev.val + 1 < m := by have := idx.isLt; omega
        rw [dif_pos hlt]
        have hidx_eq : (⟨prev.val + 1, hlt⟩ : Fin m) = idx := Fin.ext (by dsimp; omega)
        rw [hidx_eq]; linarith

private lemma mvInterpolate_dist_left (p w : MVPlane) {r : ℝ} (hr0 : 0 ≤ r) :
    dist (mvInterpolate (p, w) r) p = r * dist w p := by
  unfold mvInterpolate
  rw [Prod.dist_eq, Prod.dist_eq]
  simp only [Real.dist_eq]
  have h1 : (1 - r) * p.1 + r * w.1 - p.1 = r * (w.1 - p.1) := by ring
  have h2 : (1 - r) * p.2 + r * w.2 - p.2 = r * (w.2 - p.2) := by ring
  rw [h1, h2, abs_mul, abs_mul, abs_of_nonneg hr0, mul_max_of_nonneg _ _ hr0]

private def mvOnRay (g₁ g₂ : MVEdge) (u1 u2 : ℝ) (idx : Fin 4) (x : MVPlane) : Prop :=
  match idx with
  | ⟨0, _⟩ => ∃ u, u1 < u ∧ u < 1 ∧ mvInterpolate g₁ u = x
  | ⟨1, _⟩ => ∃ u, u2 < u ∧ u < 1 ∧ mvInterpolate g₂ u = x
  | ⟨2, _⟩ => ∃ u, 0 < u ∧ u < u1 ∧ mvInterpolate g₁ u = x
  | ⟨3, _⟩ => ∃ u, 0 < u ∧ u < u2 ∧ mvInterpolate g₂ u = x

private lemma mv_seg_same_ray {d e : MVDiagram} {f : MVPlane ≃ₜ MVPlane}
    {p q : MVPlane} {η δ : ℝ}
    {g₁ g₂ : MVEdge} {u1 u2 : ℝ}
    (hg1_q : mvInterpolate g₁ u1 = q) (hg2_q : mvInterpolate g₂ u2 = q)
    (hdet_e : mvDet g₁ g₂ ≠ 0)
    (himg : f '' mvTrace (mvClosedEdges d.vertices) = mvTrace (mvClosedEdges e.vertices))
    (hfp : f p = q)
    (hball_p : ∀ x ∈ Metric.ball p η, f x ∈ Metric.ball q δ)
    (hball_q : ∀ x ∈ Metric.ball q δ, x ∈ mvTrace (mvClosedEdges e.vertices) →
      (∃ t, 0 < t ∧ t < 1 ∧ mvInterpolate g₁ t = x) ∨ (∃ t, 0 < t ∧ t < 1 ∧ mvInterpolate g₂ t = x))
    {w : MVPlane} (hw_b : w ∈ Metric.ball p η)
    (hw_seg : ∀ s ∈ Set.Ioc (0 : ℝ) 1, mvInterpolate (p, w) s ∈ mvTrace (mvClosedEdges d.vertices) ∧ mvInterpolate (p, w) s ≠ p)
    {idx : Fin 4} (hfw : mvOnRay g₁ g₂ u1 u2 idx (f w))
    {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    mvOnRay g₁ g₂ u1 u2 idx (f (mvInterpolate (p, w) s)) := by
  have hsub_tr : ∀ r ∈ Set.Icc s 1,
      f (mvInterpolate (p, w) r) ∈ Metric.ball q δ ∧
      f (mvInterpolate (p, w) r) ∈ mvTrace (mvClosedEdges e.vertices) ∧
      f (mvInterpolate (p, w) r) ≠ q := by
    intro r ⟨hr1, hr2⟩
    have hr_pos : 0 < r := lt_of_lt_of_le hs.1 hr1
    have hrb : mvInterpolate (p, w) r ∈ Metric.ball p η := by
      rw [Metric.mem_ball, mvInterpolate_dist_left p w (le_of_lt hr_pos)]
      have hw_lt : dist w p < η := Metric.mem_ball.mp hw_b
      have hdist_nn : 0 ≤ dist w p := dist_nonneg
      nlinarith
    refine ⟨hball_p _ hrb,
      by rw [← himg]; exact ⟨_, (hw_seg r ⟨hr_pos, hr2⟩).1, rfl⟩,
      fun heq => (hw_seg r ⟨hr_pos, hr2⟩).2 (f.injective (heq.trans hfp.symm))⟩
  have hcont_g1 : ContinuousOn (fun r => edgeLin g₁ (f (mvInterpolate (p, w) r))) (Set.Icc s 1) :=
    ((edgeLin_continuous g₁).comp (f.continuous.comp (by unfold mvInterpolate; fun_prop))).continuousOn
  have hcont_g2 : ContinuousOn (fun r => edgeLin g₂ (f (mvInterpolate (p, w) r))) (Set.Icc s 1) :=
    ((edgeLin_continuous g₂).comp (f.continuous.comp (by unfold mvInterpolate; fun_prop))).continuousOn
  have hfw1 : mvInterpolate (p, w) 1 = w := by unfold mvInterpolate; exact Prod.ext (by ring) (by ring)
  have hnz_or : ∀ r ∈ Set.Icc s 1,
      (edgeLin g₁ (f (mvInterpolate (p, w) r)) = 0 ∧ edgeLin g₂ (f (mvInterpolate (p, w) r)) ≠ 0) ∨
      (edgeLin g₂ (f (mvInterpolate (p, w) r)) = 0 ∧ edgeLin g₁ (f (mvInterpolate (p, w) r)) ≠ 0) := by
    intro r hr
    obtain ⟨hfb, hftr, hfne⟩ := hsub_tr r hr
    rcases hball_q _ hfb hftr with ⟨u, _, _, hgu⟩ | ⟨u, _, _, hgu⟩
    · left; rw [← hgu, edgeLin_interp]; refine ⟨rfl, ?_⟩
      rw [edgeLin_other_interp (hg2_q.trans hg1_q.symm) u]
      have hdet2 : mvDet g₂ g₁ = -mvDet g₁ g₂ := by unfold mvDet; ring
      rw [hdet2]
      exact mul_ne_zero (sub_ne_zero.mpr (fun heq => hfne (by rw [← hgu, heq, hg1_q]))) (neg_ne_zero.mpr hdet_e)
    · right; rw [← hgu, edgeLin_interp]; refine ⟨rfl, ?_⟩
      rw [edgeLin_other_interp (hg1_q.trans hg2_q.symm) u]
      exact mul_ne_zero (sub_ne_zero.mpr (fun heq => hfne (by rw [← hgu, heq, hg2_q]))) hdet_e
  obtain ⟨hfb, hftr, hfne⟩ := hsub_tr s ⟨le_refl s, hs.2⟩
  fin_cases idx
  · rcases hfw with ⟨u, hu_gt, _, hgu⟩
    have hψ1 : edgeLin g₂ (f (mvInterpolate (p, w) 1)) ≠ 0 := by
      rw [hfw1, ← hgu, edgeLin_other_interp (hg2_q.trans hg1_q.symm) u]
      have hdet2 : mvDet g₂ g₁ = -mvDet g₁ g₂ := by unfold mvDet; ring
      rw [hdet2]; exact mul_ne_zero (sub_ne_zero.mpr (ne_of_gt hu_gt)) (neg_ne_zero.mpr hdet_e)
    obtain ⟨hφs, hsign⟩ := mv_sign_pres_on_Icc hs.2 _ _ hcont_g1 hcont_g2 hnz_or hψ1
    rcases hball_q _ hfb hftr with ⟨v, hv0, hv1, hgv⟩ | ⟨v, _, _, hgv⟩
    · have hdet2 : mvDet g₂ g₁ = -mvDet g₁ g₂ := by unfold mvDet; ring
      rw [← hgv, hfw1, ← hgu, edgeLin_other_interp (hg2_q.trans hg1_q.symm) v,
          edgeLin_other_interp (hg2_q.trans hg1_q.symm) u, hdet2] at hsign
      have hv_gt : u1 < v := by
        have hsq : 0 < (-mvDet g₁ g₂) * (-mvDet g₁ g₂) := mul_self_pos.mpr (neg_ne_zero.mpr hdet_e)
        have hmul : ((v - u1) * -mvDet g₁ g₂) * ((u - u1) * -mvDet g₁ g₂) = ((v - u1) * (u - u1)) * ((-mvDet g₁ g₂) * (-mvDet g₁ g₂)) := by ring
        rw [hmul] at hsign
        have hpos : 0 < (v - u1) * (u - u1) := pos_of_mul_pos_left hsign (le_of_lt hsq)
        nlinarith
      exact ⟨v, hv_gt, hv1, hgv⟩
    · exfalso; rw [← hgv, edgeLin_other_interp (hg1_q.trans hg2_q.symm) v] at hφs
      have hv_eq : v = u2 := sub_eq_zero.mp ((mul_eq_zero.mp hφs).resolve_right hdet_e)
      exact hfne (by rw [← hgv, hv_eq, hg2_q])
  · rcases hfw with ⟨u, hu_gt, _, hgu⟩
    have hψ1 : edgeLin g₁ (f (mvInterpolate (p, w) 1)) ≠ 0 := by
      rw [hfw1, ← hgu, edgeLin_other_interp (hg1_q.trans hg2_q.symm) u]
      exact mul_ne_zero (sub_ne_zero.mpr (ne_of_gt hu_gt)) hdet_e
    obtain ⟨hφs, hsign⟩ := mv_sign_pres_on_Icc hs.2 _ _ hcont_g2 hcont_g1 (fun r hr => (hnz_or r hr).symm) hψ1
    rcases hball_q _ hfb hftr with ⟨v, _, _, hgv⟩ | ⟨v, hv0, hv1, hgv⟩
    · exfalso; rw [← hgv, edgeLin_other_interp (hg2_q.trans hg1_q.symm) v] at hφs
      have hdet2 : mvDet g₂ g₁ = -mvDet g₁ g₂ := by unfold mvDet; ring
      rw [hdet2] at hφs
      have hv_eq : v = u1 := sub_eq_zero.mp ((mul_eq_zero.mp hφs).resolve_right (neg_ne_zero.mpr hdet_e))
      exact hfne (by rw [← hgv, hv_eq, hg1_q])
    · rw [← hgv, hfw1, ← hgu, edgeLin_other_interp (hg1_q.trans hg2_q.symm) v,
          edgeLin_other_interp (hg1_q.trans hg2_q.symm) u] at hsign
      have hv_gt : u2 < v := by
        have hsq : 0 < mvDet g₁ g₂ * mvDet g₁ g₂ := mul_self_pos.mpr hdet_e
        have hmul : ((v - u2) * mvDet g₁ g₂) * ((u - u2) * mvDet g₁ g₂) = ((v - u2) * (u - u2)) * (mvDet g₁ g₂ * mvDet g₁ g₂) := by ring
        rw [hmul] at hsign
        have hpos : 0 < (v - u2) * (u - u2) := pos_of_mul_pos_left hsign (le_of_lt hsq)
        nlinarith
      exact ⟨v, hv_gt, hv1, hgv⟩
  · rcases hfw with ⟨u, _, hu_lt, hgu⟩
    have hψ1 : edgeLin g₂ (f (mvInterpolate (p, w) 1)) ≠ 0 := by
      rw [hfw1, ← hgu, edgeLin_other_interp (hg2_q.trans hg1_q.symm) u]
      have hdet2 : mvDet g₂ g₁ = -mvDet g₁ g₂ := by unfold mvDet; ring
      rw [hdet2]; exact mul_ne_zero (sub_ne_zero.mpr (ne_of_lt hu_lt)) (neg_ne_zero.mpr hdet_e)
    obtain ⟨hφs, hsign⟩ := mv_sign_pres_on_Icc hs.2 _ _ hcont_g1 hcont_g2 hnz_or hψ1
    rcases hball_q _ hfb hftr with ⟨v, hv0, _, hgv⟩ | ⟨v, _, _, hgv⟩
    · have hdet2 : mvDet g₂ g₁ = -mvDet g₁ g₂ := by unfold mvDet; ring
      rw [← hgv, hfw1, ← hgu, edgeLin_other_interp (hg2_q.trans hg1_q.symm) v,
          edgeLin_other_interp (hg2_q.trans hg1_q.symm) u, hdet2] at hsign
      have hv_lt : v < u1 := by
        have hsq : 0 < (-mvDet g₁ g₂) * (-mvDet g₁ g₂) := mul_self_pos.mpr (neg_ne_zero.mpr hdet_e)
        have hmul : ((v - u1) * -mvDet g₁ g₂) * ((u - u1) * -mvDet g₁ g₂) = ((v - u1) * (u - u1)) * ((-mvDet g₁ g₂) * (-mvDet g₁ g₂)) := by ring
        rw [hmul] at hsign
        have hpos : 0 < (v - u1) * (u - u1) := pos_of_mul_pos_left hsign (le_of_lt hsq)
        nlinarith
      exact ⟨v, hv0, hv_lt, hgv⟩
    · exfalso; rw [← hgv, edgeLin_other_interp (hg1_q.trans hg2_q.symm) v] at hφs
      have hv_eq : v = u2 := sub_eq_zero.mp ((mul_eq_zero.mp hφs).resolve_right hdet_e)
      exact hfne (by rw [← hgv, hv_eq, hg2_q])
  · rcases hfw with ⟨u, _, hu_lt, hgu⟩
    have hψ1 : edgeLin g₁ (f (mvInterpolate (p, w) 1)) ≠ 0 := by
      rw [hfw1, ← hgu, edgeLin_other_interp (hg1_q.trans hg2_q.symm) u]
      exact mul_ne_zero (sub_ne_zero.mpr (ne_of_lt hu_lt)) hdet_e
    obtain ⟨hφs, hsign⟩ := mv_sign_pres_on_Icc hs.2 _ _ hcont_g2 hcont_g1 (fun r hr => (hnz_or r hr).symm) hψ1
    rcases hball_q _ hfb hftr with ⟨v, _, _, hgv⟩ | ⟨v, hv0, _, hgv⟩
    · exfalso; rw [← hgv, edgeLin_other_interp (hg2_q.trans hg1_q.symm) v] at hφs
      have hdet2 : mvDet g₂ g₁ = -mvDet g₁ g₂ := by unfold mvDet; ring
      rw [hdet2] at hφs
      have hv_eq : v = u1 := sub_eq_zero.mp ((mul_eq_zero.mp hφs).resolve_right (neg_ne_zero.mpr hdet_e))
      exact hfne (by rw [← hgv, hv_eq, hg1_q])
    · rw [← hgv, hfw1, ← hgu, edgeLin_other_interp (hg1_q.trans hg2_q.symm) v,
          edgeLin_other_interp (hg1_q.trans hg2_q.symm) u] at hsign
      have hv_lt : v < u2 := by
        have hsq : 0 < mvDet g₁ g₂ * mvDet g₁ g₂ := mul_self_pos.mpr hdet_e
        have hmul : ((v - u2) * mvDet g₁ g₂) * ((u - u2) * mvDet g₁ g₂) = ((v - u2) * (u - u2)) * (mvDet g₁ g₂ * mvDet g₁ g₂) := by ring
        rw [hmul] at hsign
        have hpos : 0 < (v - u2) * (u - u2) := pos_of_mul_pos_left hsign (le_of_lt hsq)
        nlinarith
      exact ⟨v, hv0, hv_lt, hgv⟩

private lemma mvInterpolate_mem_ball {p x y : MVPlane} {η s : ℝ}
    (hx : x ∈ Metric.ball p η) (hy : y ∈ Metric.ball p η) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    mvInterpolate (x, y) s ∈ Metric.ball p η := by
  rw [Metric.mem_ball, Prod.dist_eq] at hx hy ⊢
  simp only [Real.dist_eq] at hx hy ⊢
  have hx1 : |x.1 - p.1| < η := (max_lt_iff.mp hx).1
  have hx2 : |x.2 - p.2| < η := (max_lt_iff.mp hx).2
  have hy1 : |y.1 - p.1| < η := (max_lt_iff.mp hy).1
  have hy2 : |y.2 - p.2| < η := (max_lt_iff.mp hy).2
  have h1d : ∀ a b : ℝ, |a| < η → |b| < η → |(1 - s) * a + s * b| < η := fun a b ha hb => by
    have htri := abs_add_le ((1 - s) * a) (s * b)
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs1), abs_of_nonneg hs0] at htri
    have hm : max |a| |b| < η := max_lt ha hb
    have hle1 : (1 - s) * |a| ≤ (1 - s) * max |a| |b| := mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hs1)
    have hle2 : s * |b| ≤ s * max |a| |b| := mul_le_mul_of_nonneg_left (le_max_right _ _) hs0
    linarith
  unfold mvInterpolate
  have h1 : (1 - s) * x.1 + s * y.1 - p.1 = (1 - s) * (x.1 - p.1) + s * (y.1 - p.1) := by ring
  have h2 : (1 - s) * x.2 + s * y.2 - p.2 = (1 - s) * (x.2 - p.2) + s * (y.2 - p.2) := by ring
  rw [h1, h2]
  exact max_lt (h1d _ _ hx1 hy1) (h1d _ _ hx2 hy2)

private lemma mv_ray_inj {d e : MVDiagram} {f : MVPlane ≃ₜ MVPlane}
    {p q : MVPlane} {η δ : ℝ}
    {g₁ g₂ : MVEdge} {u1 u2 : ℝ}
    (hg1_ne : g₁.1 ≠ g₁.2) (hg2_ne : g₂.1 ≠ g₂.2)
    (hg1_q : mvInterpolate g₁ u1 = q) (hg2_q : mvInterpolate g₂ u2 = q)
    (hdet_e : mvDet g₁ g₂ ≠ 0)
    (himg : f '' mvTrace (mvClosedEdges d.vertices) = mvTrace (mvClosedEdges e.vertices))
    (hfp : f p = q)
    (hball_p : ∀ x ∈ Metric.ball p η, f x ∈ Metric.ball q δ)
    (hball_q : ∀ x ∈ Metric.ball q δ, x ∈ mvTrace (mvClosedEdges e.vertices) →
      (∃ t, 0 < t ∧ t < 1 ∧ mvInterpolate g₁ t = x) ∨ (∃ t, 0 < t ∧ t < 1 ∧ mvInterpolate g₂ t = x))
    (x y : MVPlane) (hx_b : x ∈ Metric.ball p η) (hy_b : y ∈ Metric.ball p η)
    (hx_seg : ∀ s ∈ Set.Ioc (0 : ℝ) 1, mvInterpolate (p, x) s ∈ mvTrace (mvClosedEdges d.vertices) ∧ mvInterpolate (p, x) s ≠ p)
    (hy_seg : ∀ s ∈ Set.Ioc (0 : ℝ) 1, mvInterpolate (p, y) s ∈ mvTrace (mvClosedEdges d.vertices) ∧ mvInterpolate (p, y) s ≠ p)
    (hdisj : ∀ s₁ ∈ Set.Ioc (0 : ℝ) 1, ∀ s₂ ∈ Set.Ioc (0 : ℝ) 1, mvInterpolate (p, x) s₁ ≠ mvInterpolate (p, y) s₂)
    (idx : Fin 4) (hfx : mvOnRay g₁ g₂ u1 u2 idx (f x)) (hfy : mvOnRay g₁ g₂ u1 u2 idx (f y)) : False := by
  have hcont_dx : ContinuousOn (fun s => dist (f (mvInterpolate (p, x) s)) q) (Set.Icc 0 1) :=
    ((continuous_dist.comp (f.continuous.comp (by unfold mvInterpolate; fun_prop) |>.prodMk continuous_const))).continuousOn
  have hcont_dy : ContinuousOn (fun s => dist (f (mvInterpolate (p, y) s)) q) (Set.Icc 0 1) :=
    ((continuous_dist.comp (f.continuous.comp (by unfold mvInterpolate; fun_prop) |>.prodMk continuous_const))).continuousOn
  have hx0 : dist (f (mvInterpolate (p, x) 0)) q = 0 := by
    have : mvInterpolate (p, x) 0 = p := by unfold mvInterpolate; exact Prod.ext (by ring) (by ring)
    rw [this, hfp, dist_self]
  have hy0 : dist (f (mvInterpolate (p, y) 0)) q = 0 := by
    have : mvInterpolate (p, y) 0 = p := by unfold mvInterpolate; exact Prod.ext (by ring) (by ring)
    rw [this, hfp, dist_self]
  have hx1 : mvInterpolate (p, x) 1 = x := by unfold mvInterpolate; exact Prod.ext (by ring) (by ring)
  have hy1 : mvInterpolate (p, y) 1 = y := by unfold mvInterpolate; exact Prod.ext (by ring) (by ring)
  have hdx_pos : 0 < dist (f x) q := dist_pos.mpr (fun h => (hx_seg 1 ⟨by norm_num, le_refl 1⟩).2 (by rw [hx1]; exact f.injective (h.trans hfp.symm)))
  have hdy_pos : 0 < dist (f y) q := dist_pos.mpr (fun h => (hy_seg 1 ⟨by norm_num, le_refl 1⟩).2 (by rw [hy1]; exact f.injective (h.trans hfp.symm)))
  let D := min (dist (f x) q) (dist (f y) q) / 2
  have hD_pos : 0 < D := half_pos (lt_min hdx_pos hdy_pos)
  have hD_x : D ∈ Set.Icc (dist (f (mvInterpolate (p, x) 0)) q) (dist (f (mvInterpolate (p, x) 1)) q) := by
    rw [hx0, hx1]; exact ⟨le_of_lt hD_pos, by dsimp [D]; linarith [min_le_left (dist (f x) q) (dist (f y) q)]⟩
  have hD_y : D ∈ Set.Icc (dist (f (mvInterpolate (p, y) 0)) q) (dist (f (mvInterpolate (p, y) 1)) q) := by
    rw [hy0, hy1]; exact ⟨le_of_lt hD_pos, by dsimp [D]; linarith [min_le_right (dist (f x) q) (dist (f y) q)]⟩
  obtain ⟨sx, hsx, hfx_D⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont_dx hD_x
  obtain ⟨sy, hsy, hfy_D⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont_dy hD_y
  dsimp only at hfx_D hfy_D
  have hsx_pos : 0 < sx := lt_of_le_of_ne hsx.1 (fun h => by rw [← h, hx0] at hfx_D; linarith)
  have hsy_pos : 0 < sy := lt_of_le_of_ne hsy.1 (fun h => by rw [← h, hy0] at hfy_D; linarith)
  have hrx := mv_seg_same_ray hg1_q hg2_q hdet_e himg hfp hball_p hball_q hx_b hx_seg hfx ⟨hsx_pos, hsx.2⟩
  have hry := mv_seg_same_ray hg1_q hg2_q hdet_e himg hfp hball_p hball_q hy_b hy_seg hfy ⟨hsy_pos, hsy.2⟩
  have heq_f : f (mvInterpolate (p, x) sx) = f (mvInterpolate (p, y) sy) := by
    have hsame_dist : ∀ (g : MVEdge) (u0 ua ub : ℝ), g.1 ≠ g.2 → mvInterpolate g u0 = q →
        dist (mvInterpolate g ua) q = dist (mvInterpolate g ub) q →
        ((u0 < ua ∧ u0 < ub) ∨ (ua < u0 ∧ ub < u0)) → mvInterpolate g ua = mvInterpolate g ub := by
      intro g u0 ua ub hgne hgq hdeq hside
      have hd_eq : ∀ u, dist (mvInterpolate g u) q = |u - u0| * dist g.1 g.2 := fun u => by
        rw [← hgq, Prod.dist_eq, Prod.dist_eq]; unfold mvInterpolate; simp only [Real.dist_eq]
        have h1 : (1 - u) * g.1.1 + u * g.2.1 - ((1 - u0) * g.1.1 + u0 * g.2.1) = -(u - u0) * (g.1.1 - g.2.1) := by ring
        have h2 : (1 - u) * g.1.2 + u * g.2.2 - ((1 - u0) * g.1.2 + u0 * g.2.2) = -(u - u0) * (g.1.2 - g.2.2) := by ring
        rw [h1, h2, abs_mul, abs_mul, abs_neg, mul_max_of_nonneg _ _ (abs_nonneg _)]
      rw [hd_eq ua, hd_eq ub] at hdeq
      have habs : |ua - u0| = |ub - u0| := mul_right_cancel₀ (ne_of_gt (dist_pos.mpr hgne)) hdeq
      have hu : ua = ub := by
        rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_pos (sub_pos.mpr h1), abs_of_pos (sub_pos.mpr h2)] at habs; linarith
        · rw [abs_of_neg (sub_neg.mpr h1), abs_of_neg (sub_neg.mpr h2)] at habs; linarith
      rw [hu]
    fin_cases idx
    · rcases hrx with ⟨ux, hux1, _, hgx⟩; rcases hry with ⟨uy, huy1, _, hgy⟩
      rw [← hgx, ← hgy]; exact hsame_dist g₁ u1 ux uy hg1_ne hg1_q (by rw [hgx, hgy, hfx_D, hfy_D]) (Or.inl ⟨hux1, huy1⟩)
    · rcases hrx with ⟨ux, hux1, _, hgx⟩; rcases hry with ⟨uy, huy1, _, hgy⟩
      rw [← hgx, ← hgy]; exact hsame_dist g₂ u2 ux uy hg2_ne hg2_q (by rw [hgx, hgy, hfx_D, hfy_D]) (Or.inl ⟨hux1, huy1⟩)
    · rcases hrx with ⟨ux, _, hux1, hgx⟩; rcases hry with ⟨uy, _, huy1, hgy⟩
      rw [← hgx, ← hgy]; exact hsame_dist g₁ u1 ux uy hg1_ne hg1_q (by rw [hgx, hgy, hfx_D, hfy_D]) (Or.inr ⟨hux1, huy1⟩)
    · rcases hrx with ⟨ux, _, hux1, hgx⟩; rcases hry with ⟨uy, _, huy1, hgy⟩
      rw [← hgx, ← hgy]; exact hsame_dist g₂ u2 ux uy hg2_ne hg2_q (by rw [hgx, hgy, hfx_D, hfy_D]) (Or.inr ⟨hux1, huy1⟩)
  exact hdisj sx ⟨hsx_pos, hsx.2⟩ sy ⟨hsy_pos, hsy.2⟩ (f.injective heq_f)

private lemma mv_no_opp_chord {d e : MVDiagram} {f : MVPlane ≃ₜ MVPlane}
    {p q : MVPlane} {η δ : ℝ}
    {e₁ e₂ g₁ g₂ : MVEdge} {u1 u2 : ℝ}
    (hu1_0 : 0 < u1) (hu1_1 : u1 < 1) (hu2_0 : 0 < u2) (hu2_1 : u2 < 1)
    (hg1_ne : g₁.1 ≠ g₁.2) (hg2_ne : g₂.1 ≠ g₂.2)
    (hg1_mem : g₁ ∈ mvClosedEdges e.vertices) (hg2_mem : g₂ ∈ mvClosedEdges e.vertices)
    (hg1_q : mvInterpolate g₁ u1 = q) (hg2_q : mvInterpolate g₂ u2 = q)
    (hdet_e : mvDet g₁ g₂ ≠ 0)
    (himg : f '' mvTrace (mvClosedEdges d.vertices) = mvTrace (mvClosedEdges e.vertices))
    (hball_p1 : ∀ x ∈ Metric.ball p η, x ∈ mvTrace (mvClosedEdges d.vertices) →
      (∃ t, 0 < t ∧ t < 1 ∧ mvInterpolate e₁ t = x) ∨ (∃ t, 0 < t ∧ t < 1 ∧ mvInterpolate e₂ t = x))
    (hball_p2 : ∀ x ∈ Metric.ball p η, f x ∈ Metric.ball q δ)
    (hδ_le1 : δ ≤ min (u1 * dist g₁.1 g₁.2) ((1 - u1) * dist g₁.1 g₁.2))
    (hδ_le2 : δ ≤ min (u2 * dist g₂.1 g₂.2) ((1 - u2) * dist g₂.1 g₂.2))
    (x y : MVPlane) (hx_b : x ∈ Metric.ball p η) (hy_b : y ∈ Metric.ball p η)
    (hchord_off : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      edgeLin e₁ (mvInterpolate (x, y) s) ≠ 0 ∧ edgeLin e₂ (mvInterpolate (x, y) s) ≠ 0)
    (cx cy : Fin 4) (hfx : mvOnRay g₁ g₂ u1 u2 cx (f x)) (hfy : mvOnRay g₁ g₂ u1 u2 cy (f y)) :
    ¬ ((cx = 0 ∧ cy = 2) ∨ (cx = 2 ∧ cy = 0) ∨ (cx = 1 ∧ cy = 3) ∨ (cx = 3 ∧ cy = 1)) := by
  intro hopp
  have hseg_nz : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      edgeLin g₁ (f (mvInterpolate (x, y) s)) ≠ 0 ∧ edgeLin g₂ (f (mvInterpolate (x, y) s)) ≠ 0 := by
    intro s hs
    have hmid_ball : mvInterpolate (x, y) s ∈ Metric.ball p η :=
      mvInterpolate_mem_ball hx_b hy_b (le_of_lt hs.1) (le_of_lt hs.2)
    have hmid_not_d : mvInterpolate (x, y) s ∉ mvTrace (mvClosedEdges d.vertices) := by
      intro htr
      rcases hball_p1 _ hmid_ball htr with ⟨t, _, _, ht⟩ | ⟨t, _, _, ht⟩
      · exact (hchord_off s hs).1 (by rw [← ht, edgeLin_interp])
      · exact (hchord_off s hs).2 (by rw [← ht, edgeLin_interp])
    have hf_ball : f (mvInterpolate (x, y) s) ∈ Metric.ball q δ := hball_p2 _ hmid_ball
    have hf_not_e : f (mvInterpolate (x, y) s) ∉ mvTrace (mvClosedEdges e.vertices) := by
      rw [← himg]; rintro ⟨z, hz, hfz⟩; exact hmid_not_d (f.injective hfz ▸ hz)
    constructor
    · intro hlin1
      have hdist1 : dist (f (mvInterpolate (x, y) s)) (mvInterpolate g₁ u1) <
          min (u1 * dist g₁.1 g₁.2) ((1 - u1) * dist g₁.1 g₁.2) := by
        rw [hg1_q]; exact lt_of_lt_of_le (Metric.mem_ball.mp hf_ball) hδ_le1
      obtain ⟨u, hu0, hu1, hgu⟩ := on_line_near_interior hu1_0 hu1_1 hg1_ne hlin1 hdist1
      exact hf_not_e ⟨g₁, hg1_mem, u, le_of_lt hu0, le_of_lt hu1, hgu⟩
    · intro hlin2
      have hdist2 : dist (f (mvInterpolate (x, y) s)) (mvInterpolate g₂ u2) <
          min (u2 * dist g₂.1 g₂.2) ((1 - u2) * dist g₂.1 g₂.2) := by
        rw [hg2_q]; exact lt_of_lt_of_le (Metric.mem_ball.mp hf_ball) hδ_le2
      obtain ⟨u, hu0, hu1, hgu⟩ := on_line_near_interior hu2_0 hu2_1 hg2_ne hlin2 hdist2
      exact hf_not_e ⟨g₂, hg2_mem, u, le_of_lt hu0, le_of_lt hu1, hgu⟩
  have h0 : mvInterpolate (x, y) 0 = x := by unfold mvInterpolate; exact Prod.ext (by ring) (by ring)
  have h1 : mvInterpolate (x, y) 1 = y := by unfold mvInterpolate; exact Prod.ext (by ring) (by ring)
  have hs1 : 0 ≤ edgeLin g₁ (f x) * edgeLin g₁ (f y) := by
    have := continuous_nonvanishing_Ioo_same_sign
      (((edgeLin_continuous g₁).comp (f.continuous.comp (by unfold mvInterpolate; fun_prop))).continuousOn)
      (fun s hs => (hseg_nz s hs).1)
    simp only [Function.comp_apply] at this; rwa [h0, h1] at this
  have hs2 : 0 ≤ edgeLin g₂ (f x) * edgeLin g₂ (f y) := by
    have := continuous_nonvanishing_Ioo_same_sign
      (((edgeLin_continuous g₂).comp (f.continuous.comp (by unfold mvInterpolate; fun_prop))).continuousOn)
      (fun s hs => (hseg_nz s hs).2)
    simp only [Function.comp_apply] at this; rwa [h0, h1] at this
  have hdet2 : mvDet g₂ g₁ = -mvDet g₁ g₂ := by unfold mvDet; ring
  have hsq1 : 0 < mvDet g₁ g₂ * mvDet g₁ g₂ := mul_self_pos.mpr hdet_e
  have hsq2 : 0 < (-mvDet g₁ g₂) * (-mvDet g₁ g₂) := mul_self_pos.mpr (neg_ne_zero.mpr hdet_e)
  rcases hopp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hfx with ⟨ux, hux, _, hgx⟩; rcases hfy with ⟨uy, _, huy, hgy⟩
    rw [← hgx, ← hgy, edgeLin_other_interp (hg2_q.trans hg1_q.symm) ux,
        edgeLin_other_interp (hg2_q.trans hg1_q.symm) uy, hdet2] at hs2
    have hmul : ((ux - u1) * -mvDet g₁ g₂) * ((uy - u1) * -mvDet g₁ g₂) = ((ux - u1) * (uy - u1)) * ((-mvDet g₁ g₂) * (-mvDet g₁ g₂)) := by ring
    rw [hmul] at hs2
    have hnn : 0 ≤ (ux - u1) * (uy - u1) := nonneg_of_mul_nonneg_left hs2 hsq2
    nlinarith
  · rcases hfx with ⟨ux, _, hux, hgx⟩; rcases hfy with ⟨uy, huy, _, hgy⟩
    rw [← hgx, ← hgy, edgeLin_other_interp (hg2_q.trans hg1_q.symm) ux,
        edgeLin_other_interp (hg2_q.trans hg1_q.symm) uy, hdet2] at hs2
    have hmul : ((ux - u1) * -mvDet g₁ g₂) * ((uy - u1) * -mvDet g₁ g₂) = ((ux - u1) * (uy - u1)) * ((-mvDet g₁ g₂) * (-mvDet g₁ g₂)) := by ring
    rw [hmul] at hs2
    have hnn : 0 ≤ (ux - u1) * (uy - u1) := nonneg_of_mul_nonneg_left hs2 hsq2
    nlinarith
  · rcases hfx with ⟨ux, hux, _, hgx⟩; rcases hfy with ⟨uy, _, huy, hgy⟩
    rw [← hgx, ← hgy, edgeLin_other_interp (hg1_q.trans hg2_q.symm) ux,
        edgeLin_other_interp (hg1_q.trans hg2_q.symm) uy] at hs1
    have hmul : ((ux - u2) * mvDet g₁ g₂) * ((uy - u2) * mvDet g₁ g₂) = ((ux - u2) * (uy - u2)) * (mvDet g₁ g₂ * mvDet g₁ g₂) := by ring
    rw [hmul] at hs1
    have hnn : 0 ≤ (ux - u2) * (uy - u2) := nonneg_of_mul_nonneg_left hs1 hsq1
    nlinarith
  · rcases hfx with ⟨ux, _, hux, hgx⟩; rcases hfy with ⟨uy, huy, _, hgy⟩
    rw [← hgx, ← hgy, edgeLin_other_interp (hg1_q.trans hg2_q.symm) ux,
        edgeLin_other_interp (hg1_q.trans hg2_q.symm) uy] at hs1
    have hmul : ((ux - u2) * mvDet g₁ g₂) * ((uy - u2) * mvDet g₁ g₂) = ((ux - u2) * (uy - u2)) * (mvDet g₁ g₂ * mvDet g₁ g₂) := by ring
    rw [hmul] at hs1
    have hnn : 0 ≤ (ux - u2) * (uy - u2) := nonneg_of_mul_nonneg_left hs1 hsq1
    nlinarith

private lemma fin4_opp_of_adj (c1 c2 c3 c4 : Fin 4)
    (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h14 : c1 ≠ c4) (h23 : c2 ≠ c3) (h24 : c2 ≠ c4) (h34 : c3 ≠ c4)
    (n12 : ¬ ((c1 = 0 ∧ c2 = 2) ∨ (c1 = 2 ∧ c2 = 0) ∨ (c1 = 1 ∧ c2 = 3) ∨ (c1 = 3 ∧ c2 = 1)))
    (n32 : ¬ ((c3 = 0 ∧ c2 = 2) ∨ (c3 = 2 ∧ c2 = 0) ∨ (c3 = 1 ∧ c2 = 3) ∨ (c3 = 3 ∧ c2 = 1)))
    (n34 : ¬ ((c3 = 0 ∧ c4 = 2) ∨ (c3 = 2 ∧ c4 = 0) ∨ (c3 = 1 ∧ c4 = 3) ∨ (c3 = 3 ∧ c4 = 1)))
    (n14 : ¬ ((c1 = 0 ∧ c4 = 2) ∨ (c1 = 2 ∧ c4 = 0) ∨ (c1 = 1 ∧ c4 = 3) ∨ (c1 = 3 ∧ c4 = 1))) :
    (c1 = 0 ∧ c3 = 2) ∨ (c1 = 2 ∧ c3 = 0) ∨ (c1 = 1 ∧ c3 = 3) ∨ (c1 = 3 ∧ c3 = 1) := by
  clear h14 h24 h34 n34 n14 c4
  fin_cases c1 <;> fin_cases c3
  all_goals first
    | exact absurd rfl h13
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    | (exfalso; fin_cases c2 <;> simp_all)

/-- Local 4-ray homeomorphism lemma: at a double point p of d, f maps the two opposite arcs
arriving/leaving along one edge of d to two opposite arcs arriving/leaving along one edge of e at q = f p. -/
private lemma homeo_preserves_opposite_arcs {d e : MVDiagram} (hd : d.Valid) (he : e.Valid)
    (hdpos : 0 < d.vertices.length) (hepos : 0 < e.vertices.length)
    {m : ℕ} (hm : 4 ≤ m)
    (Sd : Fin m ↪o ℝ) (hSd_range : Set.range Sd = (mvPassSet d hd : Set ℝ))
    (Se : Fin m ↪o ℝ) (hSe_range : Set.range Se = (mvPassSet e he : Set ℝ))
    (f : MVPlane ≃ₜ MVPlane)
    (himg : f '' mvTrace (mvClosedEdges d.vertices) = mvTrace (mvClosedEdges e.vertices))
    (hdp_iff : ∀ p, mvDoublePoint (mvClosedEdges e.vertices) (f p) ↔ mvDoublePoint (mvClosedEdges d.vertices) p)
    (π : Fin m → Fin m)
    (hπ : ∀ j : Fin m, f '' mvArcSet d hdpos (by omega) Sd j = mvArcSet e hepos (by omega) Se (π j))
    (j : Fin m) :
    let j_prev : Fin m := ⟨(j.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    ∃ k : Fin m, mvCurve e hepos (Se k) = f (mvCurve d hdpos (Sd j)) ∧
      ((π j_prev = ⟨(k.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ ∧ π j = k) ∨
       (π j_prev = k ∧ π j = ⟨(k.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩)) := by
  intro j_prev
  have hm0 : 0 < m := by omega
  have hSd_mem : ∀ i, Sd i ∈ mvPassSet d hd := fun i => by
    have : Sd i ∈ Set.range Sd := ⟨i, rfl⟩; rw [hSd_range] at this; exact this
  have hSe_mem : ∀ i, Se i ∈ mvPassSet e he := fun i => by
    have : Se i ∈ Set.range Se := ⟨i, rfl⟩; rw [hSe_range] at this; exact this
  let p := mvCurve d hdpos (Sd j)
  have hp_dp : mvDoublePoint (mvClosedEdges d.vertices) p := ((mem_mvPassSet_iff hd (Sd j)).mp (hSd_mem j)).2
  let q := f p
  have hq_dp : mvDoublePoint (mvClosedEdges e.vertices) q := (hdp_iff p).mpr hp_dp
  have hpass_at : ∀ (x : MVDiagram) (hx : x.Valid) (hxpos : 0 < x.vertices.length)
      (S : Fin m ↪o ℝ) (hS_range : Set.range S = (mvPassSet x hx : Set ℝ)) (idx : Fin m),
      ∃ (ei : Fin x.vertices.length) (t : ℝ), 0 < t ∧ t < 1 ∧
        S idx = (ei.val : ℝ) + t ∧ mvInterpolate (mvEdgeAt x.vertices hxpos ei) t = mvCurve x hxpos (S idx) := by
    intro x hx hxpos S hS_range idx
    have hmem : S idx ∈ mvPassSet x hx := by
      have : S idx ∈ Set.range S := ⟨idx, rfl⟩; rw [hS_range] at this; exact this
    obtain ⟨hico, hdp⟩ := (mem_mvPassSet_iff hx (S idx)).mp hmem
    have hfl0 : 0 ≤ Int.floor (S idx) := Int.floor_nonneg.mpr hico.1
    have hfln : (Int.floor (S idx)).toNat < x.vertices.length := by
      have : (Int.floor (S idx) : ℝ) < x.vertices.length := lt_of_le_of_lt (Int.floor_le _) hico.2
      have h1 : Int.floor (S idx) < (x.vertices.length : ℤ) := by exact_mod_cast this
      omega
    let ei : Fin x.vertices.length := ⟨(Int.floor (S idx)).toNat, hfln⟩
    let t : ℝ := S idx - Int.floor (S idx)
    have ht0 : 0 ≤ t := sub_nonneg.mpr (Int.floor_le _)
    have ht1 : t < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
    have hs_eq : S idx = (ei.val : ℝ) + t := by
      have : (ei.val : ℝ) = (Int.floor (S idx) : ℝ) := by dsimp [ei]; exact_mod_cast Int.toNat_of_nonneg hfl0
      rw [this]; exact (Int.floor_add_fract _).symm
    have hcur : mvCurve x hxpos (S idx) = mvInterpolate (mvEdgeAt x.vertices hxpos ei) t := by
      rw [hs_eq, mvCurve_on_edge x hxpos ei ht0 ht1]
    have ht_pos : 0 < t := by
      rcases eq_or_lt_of_le ht0 with ht0' | ht_pos
      · exfalso
        have hv : mvCurve x hxpos (S idx) = x.vertices[ei] := by
          rw [hcur, ← ht0']; unfold mvInterpolate mvEdgeAt; exact Prod.ext (by simp) (by simp)
        rcases hdp with ⟨e1, he1, _, _, _, hi1, _⟩
        rw [hv] at hi1; exact hx.2.2.1 x.vertices[ei] (List.getElem_mem _) e1 he1 hi1
      · exact ht_pos
    exact ⟨ei, t, ht_pos, ht1, hs_eq, hcur.symm⟩
  have hother_idx : ∀ (x : MVDiagram) (hx : x.Valid) (hxpos : 0 < x.vertices.length)
      (S : Fin m ↪o ℝ) (hS_range : Set.range S = (mvPassSet x hx : Set ℝ))
      (r : MVPlane) (hr : mvDoublePoint (mvClosedEdges x.vertices) r),
      ∃ idx₁ idx₂ : Fin m, idx₁ < idx₂ ∧
        ∀ idx : Fin m, mvCurve x hxpos (S idx) = r ↔ idx = idx₁ ∨ idx = idx₂ := by
    intro x hx hxpos S hS_range r hr
    obtain ⟨a₁, a₂, ha12, ha_iff⟩ := valid_doublePoint_passages hx hr
    have ha1 := (ha_iff a₁).mpr (Or.inl rfl)
    have ha2 := (ha_iff a₂).mpr (Or.inr rfl)
    have hs1_in : (a₁.1.val : ℝ) + a₁.2 ∈ Set.range S := by
      rw [hS_range]; refine (mem_mvPassSet_iff hx _).mpr ⟨⟨by linarith [ha1.1], by
        have : (a₁.1.val : ℝ) + 1 ≤ x.vertices.length := by exact_mod_cast a₁.1.isLt
        linarith [ha1.2.1]⟩, ?_⟩
      rw [mvCurve_on_edge x hxpos a₁.1 (le_of_lt ha1.1) ha1.2.1, ha1.2.2]; exact hr
    have hs2_in : (a₂.1.val : ℝ) + a₂.2 ∈ Set.range S := by
      rw [hS_range]; refine (mem_mvPassSet_iff hx _).mpr ⟨⟨by linarith [ha2.1], by
        have : (a₂.1.val : ℝ) + 1 ≤ x.vertices.length := by exact_mod_cast a₂.1.isLt
        linarith [ha2.2.1]⟩, ?_⟩
      rw [mvCurve_on_edge x hxpos a₂.1 (le_of_lt ha2.1) ha2.2.1, ha2.2.2]; exact hr
    rcases hs1_in with ⟨idx₁, hidx1⟩
    rcases hs2_in with ⟨idx₂, hidx2⟩
    have hlt : S idx₁ < S idx₂ := by
      rw [hidx1, hidx2]
      rcases ha12 with hlt1 | ⟨heq1, hlt2⟩
      · have : (a₁.1.val : ℝ) + 1 ≤ (a₂.1.val : ℝ) := by exact_mod_cast hlt1
        linarith [ha1.2.1, ha2.1]
      · rw [heq1]; linarith
    refine ⟨idx₁, idx₂, S.lt_iff_lt.mp hlt, fun idx => ?_⟩
    constructor
    · intro hcur
      obtain ⟨ei, t, ht0, ht1, hs_eq, hinterp⟩ := hpass_at x hx hxpos S hS_range idx
      have hp_pass : isPassage x hxpos r (ei, t) := ⟨ht0, ht1, hinterp.trans hcur⟩
      rcases (ha_iff (ei, t)).mp hp_pass with h1 | h2
      · left; exact S.injective (by rw [hs_eq, hidx1, show ei = a₁.1 from congrArg Prod.fst h1, show t = a₁.2 from congrArg Prod.snd h1])
      · right; exact S.injective (by rw [hs_eq, hidx2, show ei = a₂.1 from congrArg Prod.fst h2, show t = a₂.2 from congrArg Prod.snd h2])
    · rintro (rfl | rfl)
      · rw [hidx1, mvCurve_on_edge x hxpos a₁.1 (le_of_lt ha1.1) ha1.2.1, ha1.2.2]
      · rw [hidx2, mvCurve_on_edge x hxpos a₂.1 (le_of_lt ha2.1) ha2.2.1, ha2.2.2]
  obtain ⟨j1, j2, hj12, hj_iff⟩ := hother_idx d hd hdpos Sd hSd_range p hp_dp
  have hj_or : j = j1 ∨ j = j2 := (hj_iff j).mp rfl
  let j' : Fin m := if j = j1 then j2 else j1
  have hjj' : j ≠ j' := by
    dsimp [j']; split_ifs with h
    · exact ne_of_lt (h ▸ hj12)
    · exact ne_of_gt (hj_or.resolve_left h ▸ hj12)
  have hj'_p : mvCurve d hdpos (Sd j') = p := (hj_iff j').mpr (by dsimp [j']; split_ifs <;> simp)
  obtain ⟨k₁, k₂, hk12, hk_iff⟩ := hother_idx e he hepos Se hSe_range q hq_dp
  have hk1_q : mvCurve e hepos (Se k₁) = q := (hk_iff k₁).mpr (Or.inl rfl)
  have hk2_q : mvCurve e hepos (Se k₂) = q := (hk_iff k₂).mpr (Or.inr rfl)
  obtain ⟨ei1, t1, ht1_0, ht1_1, hSd_j, he1_p⟩ := hpass_at d hd hdpos Sd hSd_range j
  change mvInterpolate (mvEdgeAt d.vertices hdpos ei1) t1 = p at he1_p
  obtain ⟨ei2, t2, ht2_0, ht2_1, hSd_j', he2_p⟩ := hpass_at d hd hdpos Sd hSd_range j'
  rw [hj'_p] at he2_p
  obtain ⟨gi1, u1, hu1_0, hu1_1, hSe_k1, hg1_q⟩ := hpass_at e he hepos Se hSe_range k₁
  rw [hk1_q] at hg1_q
  obtain ⟨gi2, u2, hu2_0, hu2_1, hSe_k2, hg2_q⟩ := hpass_at e he hepos Se hSe_range k₂
  rw [hk2_q] at hg2_q
  let e₁ := mvEdgeAt d.vertices hdpos ei1
  let e₂ := mvEdgeAt d.vertices hdpos ei2
  let g₁ := mvEdgeAt e.vertices hepos gi1
  let g₂ := mvEdgeAt e.vertices hepos gi2
  have he12_ne : e₁ ≠ e₂ := by
    intro heq
    have hei : ei1 = ei2 := mvEdgeAt_inj d.vertices hdpos hd.2.1 heq
    have ht : t1 = t2 := mvInterpolate_inj (mvEdgeAt_ne d.vertices hd.1 hd.2.1 ei1)
      (he1_p.trans (by rw [hei]; exact he2_p.symm))
    exact hjj' (Sd.injective (by rw [hSd_j, hSd_j', hei, ht]))
  have hg12_ne : g₁ ≠ g₂ := by
    intro heq
    have hgi : gi1 = gi2 := mvEdgeAt_inj e.vertices hepos he.2.1 heq
    have hu : u1 = u2 := mvInterpolate_inj (mvEdgeAt_ne e.vertices he.1 he.2.1 gi1)
      (hg1_q.trans (by rw [hgi]; exact hg2_q.symm))
    exact ne_of_lt hk12 (Se.injective (by rw [hSe_k1, hSe_k2, hgi, hu]))
  have he1_mem : e₁ ∈ mvClosedEdges d.vertices := by
    rw [mvClosedEdges_eq_map d.vertices hdpos]; exact List.mem_map.mpr ⟨ei1, List.mem_finRange ei1, rfl⟩
  have he2_mem : e₂ ∈ mvClosedEdges d.vertices := by
    rw [mvClosedEdges_eq_map d.vertices hdpos]; exact List.mem_map.mpr ⟨ei2, List.mem_finRange ei2, rfl⟩
  have hg1_mem : g₁ ∈ mvClosedEdges e.vertices := by
    rw [mvClosedEdges_eq_map e.vertices hepos]; exact List.mem_map.mpr ⟨gi1, List.mem_finRange gi1, rfl⟩
  have hg2_mem : g₂ ∈ mvClosedEdges e.vertices := by
    rw [mvClosedEdges_eq_map e.vertices hepos]; exact List.mem_map.mpr ⟨gi2, List.mem_finRange gi2, rfl⟩
  have hdet_d : mvDet e₁ e₂ ≠ 0 :=
    (hd.2.2.2.1 e₁ he1_mem e₂ he2_mem he12_ne p ⟨t1, ht1_0, ht1_1, he1_p⟩ ⟨t2, ht2_0, ht2_1, he2_p⟩).1
  have hdet_e : mvDet g₁ g₂ ≠ 0 :=
    (he.2.2.2.1 g₁ hg1_mem g₂ hg2_mem hg12_ne q ⟨u1, hu1_0, hu1_1, hg1_q⟩ ⟨u2, hu2_0, hu2_1, hg2_q⟩).1
  obtain ⟨δ₁, hδ1_pos, hball_q1⟩ := valid_local_ball_two_edges he hg1_mem hg2_mem hg12_ne
    ⟨u1, hu1_0, hu1_1, hg1_q⟩ ⟨u2, hu2_0, hu2_1, hg2_q⟩
  have hother_dp_e : IsClosed ((mvCrossings e).erase q : Set MVPlane) := Finset.finite_toSet _ |>.isClosed
  have hq_not_other : q ∉ ((mvCrossings e).erase q : Set MVPlane) := by simp
  obtain ⟨δ₂, hδ2_pos, hball_q2⟩ := Metric.isOpen_iff.mp hother_dp_e.isOpen_compl q hq_not_other
  have hg1_ne : g₁.1 ≠ g₁.2 := mvEdgeAt_ne e.vertices he.1 he.2.1 gi1
  have hg2_ne : g₂.1 ≠ g₂.2 := mvEdgeAt_ne e.vertices he.1 he.2.1 gi2
  let δ₃ := min (min (u1 * dist g₁.1 g₁.2) ((1 - u1) * dist g₁.1 g₁.2))
                (min (u2 * dist g₂.1 g₂.2) ((1 - u2) * dist g₂.1 g₂.2))
  have hδ3_pos : 0 < δ₃ :=
    lt_min (lt_min (mul_pos hu1_0 (dist_pos.mpr hg1_ne)) (mul_pos (sub_pos.mpr hu1_1) (dist_pos.mpr hg1_ne)))
           (lt_min (mul_pos hu2_0 (dist_pos.mpr hg2_ne)) (mul_pos (sub_pos.mpr hu2_1) (dist_pos.mpr hg2_ne)))
  let δ := min (min δ₁ δ₂) δ₃
  have hδ_pos : 0 < δ := lt_min (lt_min hδ1_pos hδ2_pos) hδ3_pos
  obtain ⟨η₁, hη1_pos, hball_p1⟩ := valid_local_ball_two_edges hd he1_mem he2_mem he12_ne
    ⟨t1, ht1_0, ht1_1, he1_p⟩ ⟨t2, ht2_0, ht2_1, he2_p⟩
  obtain ⟨η₂, hη2_pos, hball_p2⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := p)) δ hδ_pos
  let η := min η₁ η₂
  have hη_pos : 0 < η := lt_min hη1_pos hη2_pos
  obtain ⟨r_j, hrj_pos, hrj_plus, hrj_minus⟩ := mv_step_arc hm0 d hd hdpos Sd hSd_range j
  obtain ⟨r_j', hrj'_pos, _, _⟩ := mv_step_arc hm0 d hd hdpos Sd hSd_range j'
  have hcont_e1 : ContinuousAt (mvInterpolate e₁) t1 := (by unfold mvInterpolate; fun_prop : Continuous (mvInterpolate e₁)).continuousAt
  have hcont_e2 : ContinuousAt (mvInterpolate e₂) t2 := (by unfold mvInterpolate; fun_prop : Continuous (mvInterpolate e₂)).continuousAt
  obtain ⟨r1, hr1_pos, hr1_ball⟩ := Metric.continuousAt_iff.mp hcont_e1 η hη_pos
  obtain ⟨r2, hr2_pos, hr2_ball⟩ := Metric.continuousAt_iff.mp hcont_e2 η hη_pos
  let r := min (min (min r_j r_j') (min (r1 / 2) (r2 / 2)))
               (min (min (t1 / 2) ((1 - t1) / 2)) (min (t2 / 2) ((1 - t2) / 2)))
  have hr_pos : 0 < r := by
    apply lt_min
    · apply lt_min (lt_min hrj_pos hrj'_pos) (lt_min (half_pos hr1_pos) (half_pos hr2_pos))
    · apply lt_min (lt_min (half_pos ht1_0) (half_pos (sub_pos.mpr ht1_1)))
                   (lt_min (half_pos ht2_0) (half_pos (sub_pos.mpr ht2_1)))
  have hr_r1 : r < r1 := by have : r ≤ r1 / 2 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)); linarith
  have hr_r2 : r < r2 := by have : r ≤ r2 / 2 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)); linarith
  have hr_rj : r ≤ r_j := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hr_t1a : r < t1 := by have : r ≤ t1 / 2 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)); linarith
  have hr_t1b : r < 1 - t1 := by have : r ≤ (1 - t1) / 2 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)); linarith
  have hr_t2a : r < t2 := by have : r ≤ t2 / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)); linarith
  have hr_t2b : r < 1 - t2 := by have : r ≤ (1 - t2) / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)); linarith
  let a1 := mvInterpolate e₁ (t1 + r)
  let a2 := mvInterpolate e₂ (t2 + r)
  let a3 := mvInterpolate e₁ (t1 - r)
  let a4 := mvInterpolate e₂ (t2 - r)
  have ha1_arc : a1 ∈ mvArcSet d hdpos hm0 Sd j := by
    have h := hrj_plus r hr_pos hr_rj
    have heq : Sd j + r = (ei1.val : ℝ) + (t1 + r) := by linarith
    rw [heq, mvCurve_on_edge d hdpos ei1 (by linarith) (by linarith)] at h; exact h
  have ha3_arc : a3 ∈ mvArcSet d hdpos hm0 Sd j_prev := by
    have h := hrj_minus r hr_pos hr_rj
    have heq : Sd j - r = (ei1.val : ℝ) + (t1 - r) := by linarith
    rw [heq, mvCurve_on_edge d hdpos ei1 (by linarith) (by linarith)] at h; exact h
  have ha1_ball : a1 ∈ Metric.ball p η := by rw [Metric.mem_ball, show p = mvInterpolate e₁ t1 from he1_p.symm]; apply hr1_ball; rw [Real.dist_eq]; simp [abs_of_pos hr_pos, hr_r1]
  have ha2_ball : a2 ∈ Metric.ball p η := by rw [Metric.mem_ball, ← he2_p]; apply hr2_ball; rw [Real.dist_eq]; simp [abs_of_pos hr_pos, hr_r2]
  have ha3_ball : a3 ∈ Metric.ball p η := by rw [Metric.mem_ball, show p = mvInterpolate e₁ t1 from he1_p.symm]; apply hr1_ball; rw [Real.dist_eq]; simp [abs_of_pos hr_pos, hr_r1]
  have ha4_ball : a4 ∈ Metric.ball p η := by rw [Metric.mem_ball, ← he2_p]; apply hr2_ball; rw [Real.dist_eq]; simp [abs_of_pos hr_pos, hr_r2]
  let onRay := mvOnRay g₁ g₂ u1 u2
  have hfa_ray : ∀ (a : MVPlane) (ha_tr : a ∈ mvTrace (mvClosedEdges d.vertices))
      (ha_ne : a ≠ p) (ha_b : a ∈ Metric.ball p η), ∃ idx : Fin 4, onRay idx (f a) := by
    intro a ha_tr ha_ne ha_b
    have hfb : f a ∈ Metric.ball q δ := hball_p2 (Metric.ball_subset_ball (min_le_right _ _) ha_b)
    have hftr : f a ∈ mvTrace (mvClosedEdges e.vertices) := by rw [← himg]; exact ⟨a, ha_tr, rfl⟩
    have hfne : f a ≠ q := fun h => ha_ne (f.injective h)
    rcases hball_q1 (f a) (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _)) hfb) hftr with
      ⟨u, hu0, hu1, hgu⟩ | ⟨u, hu0, hu1, hgu⟩
    · rcases lt_trichotomy u u1 with hlt | rfl | hgt
      · exact ⟨⟨2, by decide⟩, u, hu0, hlt, hgu⟩
      · exact absurd (hgu.symm.trans hg1_q) hfne
      · exact ⟨⟨0, by decide⟩, u, hgt, hu1, hgu⟩
    · rcases lt_trichotomy u u2 with hlt | rfl | hgt
      · exact ⟨⟨3, by decide⟩, u, hu0, hlt, hgu⟩
      · exact absurd (hgu.symm.trans hg2_q) hfne
      · exact ⟨⟨1, by decide⟩, u, hgt, hu1, hgu⟩
  -- Each of a1, a2, a3, a4 is in trace(d), ≠ p, in ball p η
  have ha1_tr : a1 ∈ mvTrace (mvClosedEdges d.vertices) := ⟨e₁, he1_mem, t1 + r, by linarith, by linarith, rfl⟩
  have ha2_tr : a2 ∈ mvTrace (mvClosedEdges d.vertices) := ⟨e₂, he2_mem, t2 + r, by linarith, by linarith, rfl⟩
  have ha3_tr : a3 ∈ mvTrace (mvClosedEdges d.vertices) := ⟨e₁, he1_mem, t1 - r, by linarith, by linarith, rfl⟩
  have ha4_tr : a4 ∈ mvTrace (mvClosedEdges d.vertices) := ⟨e₂, he2_mem, t2 - r, by linarith, by linarith, rfl⟩
  have he1_ne : e₁.1 ≠ e₁.2 := mvEdgeAt_ne d.vertices hd.1 hd.2.1 ei1
  have he2_ne : e₂.1 ≠ e₂.2 := mvEdgeAt_ne d.vertices hd.1 hd.2.1 ei2
  have ha1_ne : a1 ≠ p := fun h => by have := mvInterpolate_inj he1_ne (h.trans he1_p.symm); linarith
  have ha2_ne : a2 ≠ p := fun h => by have := mvInterpolate_inj he2_ne (h.trans he2_p.symm); linarith
  have ha3_ne : a3 ≠ p := fun h => by have := mvInterpolate_inj he1_ne (h.trans he1_p.symm); linarith
  have ha4_ne : a4 ≠ p := fun h => by have := mvInterpolate_inj he2_ne (h.trans he2_p.symm); linarith
  obtain ⟨c1, hc1⟩ := hfa_ray a1 ha1_tr ha1_ne ha1_ball
  obtain ⟨c2, hc2⟩ := hfa_ray a2 ha2_tr ha2_ne ha2_ball
  obtain ⟨c3, hc3⟩ := hfa_ray a3 ha3_tr ha3_ne ha3_ball
  obtain ⟨c4, hc4⟩ := hfa_ray a4 ha4_tr ha4_ne ha4_ball
  have hray_inj := mv_ray_inj (η := η) (δ := δ) hg1_ne hg2_ne hg1_q hg2_q hdet_e himg rfl
    (fun z hz => hball_p2 (Metric.ball_subset_ball (min_le_right _ _) hz))
    (fun z hz htr => hball_q1 z (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _)) hz) htr)
  -- Helper for segments (p, a_i]
  have hseg_e1p : ∀ s ∈ Set.Ioc (0 : ℝ) 1, mvInterpolate (p, a1) s = mvInterpolate e₁ (t1 + s * r) := fun s _ => by
    rw [← he1_p]; unfold a1 mvInterpolate; exact Prod.ext (by ring) (by ring)
  have hseg_e2p : ∀ s ∈ Set.Ioc (0 : ℝ) 1, mvInterpolate (p, a2) s = mvInterpolate e₂ (t2 + s * r) := fun s _ => by
    rw [← he2_p]; unfold a2 mvInterpolate; exact Prod.ext (by ring) (by ring)
  have hseg_e1m : ∀ s ∈ Set.Ioc (0 : ℝ) 1, mvInterpolate (p, a3) s = mvInterpolate e₁ (t1 - s * r) := fun s _ => by
    rw [← he1_p]; unfold a3 mvInterpolate; exact Prod.ext (by ring) (by ring)
  have hseg_e2m : ∀ s ∈ Set.Ioc (0 : ℝ) 1, mvInterpolate (p, a4) s = mvInterpolate e₂ (t2 - s * r) := fun s _ => by
    rw [← he2_p]; unfold a4 mvInterpolate; exact Prod.ext (by ring) (by ring)
  have hsr_bounds : ∀ s ∈ Set.Ioc (0 : ℝ) 1, 0 < s * r ∧ s * r ≤ r := fun s hs =>
    ⟨mul_pos hs.1 hr_pos, mul_le_of_le_one_left (le_of_lt hr_pos) hs.2⟩
  have ha1_seg : ∀ s ∈ Set.Ioc (0 : ℝ) 1, mvInterpolate (p, a1) s ∈ mvTrace (mvClosedEdges d.vertices) ∧ mvInterpolate (p, a1) s ≠ p := fun s hs => by
    rw [hseg_e1p s hs]; obtain ⟨h0, h1⟩ := hsr_bounds s hs
    exact ⟨⟨e₁, he1_mem, t1 + s * r, by linarith, by linarith, rfl⟩,
      fun h => by have := mvInterpolate_inj he1_ne (h.trans he1_p.symm); linarith⟩
  have ha2_seg : ∀ s ∈ Set.Ioc (0 : ℝ) 1, mvInterpolate (p, a2) s ∈ mvTrace (mvClosedEdges d.vertices) ∧ mvInterpolate (p, a2) s ≠ p := fun s hs => by
    rw [hseg_e2p s hs]; obtain ⟨h0, h1⟩ := hsr_bounds s hs
    exact ⟨⟨e₂, he2_mem, t2 + s * r, by linarith, by linarith, rfl⟩,
      fun h => by have := mvInterpolate_inj he2_ne (h.trans he2_p.symm); linarith⟩
  have ha3_seg : ∀ s ∈ Set.Ioc (0 : ℝ) 1, mvInterpolate (p, a3) s ∈ mvTrace (mvClosedEdges d.vertices) ∧ mvInterpolate (p, a3) s ≠ p := fun s hs => by
    rw [hseg_e1m s hs]; obtain ⟨h0, h1⟩ := hsr_bounds s hs
    exact ⟨⟨e₁, he1_mem, t1 - s * r, by linarith, by linarith, rfl⟩,
      fun h => by have := mvInterpolate_inj he1_ne (h.trans he1_p.symm); linarith⟩
  have ha4_seg : ∀ s ∈ Set.Ioc (0 : ℝ) 1, mvInterpolate (p, a4) s ∈ mvTrace (mvClosedEdges d.vertices) ∧ mvInterpolate (p, a4) s ≠ p := fun s hs => by
    rw [hseg_e2m s hs]; obtain ⟨h0, h1⟩ := hsr_bounds s hs
    exact ⟨⟨e₂, he2_mem, t2 - s * r, by linarith, by linarith, rfl⟩,
      fun h => by have := mvInterpolate_inj he2_ne (h.trans he2_p.symm); linarith⟩
  have hdisj_e1_e2 : ∀ {u v : ℝ}, u ≠ t1 → mvInterpolate e₁ u ≠ mvInterpolate e₂ v := fun {u v} hu heq => by
    have hlin := edgeLin_other_interp (he1_p.trans he2_p.symm) v
    rw [← heq, edgeLin_interp] at hlin
    have hv : v = t2 := sub_eq_zero.mp ((mul_eq_zero.mp hlin.symm).resolve_right hdet_d)
    rw [hv, he2_p] at heq
    exact hu (mvInterpolate_inj he1_ne (heq.trans he1_p.symm))
  have hc12 : c1 ≠ c2 := fun h => hray_inj a1 a2 ha1_ball ha2_ball ha1_seg ha2_seg
    (fun s1 hs1 s2 hs2 heq => by rw [hseg_e1p s1 hs1, hseg_e2p s2 hs2] at heq; exact hdisj_e1_e2 (by have := mul_pos hs1.1 hr_pos; linarith) heq)
    c1 hc1 (h ▸ hc2)
  have hc13 : c1 ≠ c3 := fun h => hray_inj a1 a3 ha1_ball ha3_ball ha1_seg ha3_seg
    (fun s1 hs1 s2 hs2 heq => by rw [hseg_e1p s1 hs1, hseg_e1m s2 hs2] at heq; have := mvInterpolate_inj he1_ne heq; have := mul_pos hs1.1 hr_pos; have := mul_pos hs2.1 hr_pos; linarith)
    c1 hc1 (h ▸ hc3)
  have hc14 : c1 ≠ c4 := fun h => hray_inj a1 a4 ha1_ball ha4_ball ha1_seg ha4_seg
    (fun s1 hs1 s2 hs2 heq => by rw [hseg_e1p s1 hs1, hseg_e2m s2 hs2] at heq; exact hdisj_e1_e2 (by have := mul_pos hs1.1 hr_pos; linarith) heq)
    c1 hc1 (h ▸ hc4)
  have hc23 : c2 ≠ c3 := fun h => hray_inj a2 a3 ha2_ball ha3_ball ha2_seg ha3_seg
    (fun s1 hs1 s2 hs2 heq => by rw [hseg_e2p s1 hs1, hseg_e1m s2 hs2] at heq; exact hdisj_e1_e2 (by have := mul_pos hs2.1 hr_pos; linarith) heq.symm)
    c2 hc2 (h ▸ hc3)
  have hc24 : c2 ≠ c4 := fun h => hray_inj a2 a4 ha2_ball ha4_ball ha2_seg ha4_seg
    (fun s1 hs1 s2 hs2 heq => by rw [hseg_e2p s1 hs1, hseg_e2m s2 hs2] at heq; have := mvInterpolate_inj he2_ne heq; have := mul_pos hs1.1 hr_pos; have := mul_pos hs2.1 hr_pos; linarith)
    c2 hc2 (h ▸ hc4)
  have hc34 : c3 ≠ c4 := fun h => hray_inj a3 a4 ha3_ball ha4_ball ha3_seg ha4_seg
    (fun s1 hs1 s2 hs2 heq => by rw [hseg_e1m s1 hs1, hseg_e2m s2 hs2] at heq; exact hdisj_e1_e2 (by have := mul_pos hs1.1 hr_pos; linarith) heq)
    c3 hc3 (h ▸ hc4)
  have hno_opp := mv_no_opp_chord (η := η) (δ := δ) hu1_0 hu1_1 hu2_0 hu2_1 hg1_ne hg2_ne hg1_mem hg2_mem hg1_q hg2_q hdet_e himg
    (fun z hz htr => hball_p1 z (Metric.ball_subset_ball (min_le_left _ _) hz) htr)
    (fun z hz => hball_p2 (Metric.ball_subset_ball (min_le_right _ _) hz))
    (le_trans (min_le_right _ _) (min_le_left _ _))
    (le_trans (min_le_right _ _) (min_le_right _ _))
  have h12_no := hno_opp a1 a2 ha1_ball ha2_ball
    (fun s hs => open_chord_off_lines (he1_p.trans he2_p.symm) hdet_d (by linarith) (by linarith) hs.1 hs.2) c1 c2 hc1 hc2
  have h23_no := hno_opp a3 a2 ha3_ball ha2_ball
    (fun s hs => open_chord_off_lines (he1_p.trans he2_p.symm) hdet_d (by linarith) (by linarith) hs.1 hs.2) c3 c2 hc3 hc2
  have h34_no := hno_opp a3 a4 ha3_ball ha4_ball
    (fun s hs => open_chord_off_lines (he1_p.trans he2_p.symm) hdet_d (by linarith) (by linarith) hs.1 hs.2) c3 c4 hc3 hc4
  have h41_no := hno_opp a1 a4 ha1_ball ha4_ball
    (fun s hs => open_chord_off_lines (he1_p.trans he2_p.symm) hdet_d (by linarith) (by linarith) hs.1 hs.2) c1 c4 hc1 hc4
  -- Pure Fin 4 combinatorics: c1,c2,c3,c4 distinct and none of (c1,c2),(c3,c2),(c3,c4),(c1,c4) opposite => (c1,c3) opposite!
  have hc13_opp : (c1 = 0 ∧ c3 = 2) ∨ (c1 = 2 ∧ c3 = 0) ∨ (c1 = 1 ∧ c3 = 3) ∨ (c1 = 3 ∧ c3 = 1) :=
    fin4_opp_of_adj c1 c2 c3 c4 hc12 hc13 hc14 hc23 hc24 hc34 h12_no h23_no h34_no h41_no
  -- Map ray membership to arc membership via hray_in_arc!
  have hfa1_ball : f a1 ∈ Metric.ball q δ := hball_p2 (Metric.ball_subset_ball (min_le_right _ _) ha1_ball)
  have hfa3_ball : f a3 ∈ Metric.ball q δ := hball_p2 (Metric.ball_subset_ball (min_le_right _ _) ha3_ball)
  have hfa1_in_πj : f a1 ∈ mvArcSet e hepos hm0 Se (π j) := by rw [← hπ j]; exact ⟨a1, ha1_arc, rfl⟩
  have hfa3_in_πjp : f a3 ∈ mvArcSet e hepos hm0 Se (π j_prev) := by rw [← hπ j_prev]; exact ⟨a3, ha3_arc, rfl⟩
  have hray_arc_eq : ∀ (x : MVPlane) (k_arc : Fin m) (idx : Fin 4),
      x ∈ Metric.ball q δ → x ∈ mvArcSet e hepos hm0 Se k_arc → onRay idx x →
      match idx with
      | ⟨0, _⟩ => k_arc = k₁
      | ⟨1, _⟩ => k_arc = k₂
      | ⟨2, _⟩ => k_arc = ⟨(k₁.val + m - 1) % m, Nat.mod_lt _ hm0⟩
      | ⟨3, _⟩ => k_arc = ⟨(k₂.val + m - 1) % m, Nat.mod_lt _ hm0⟩ := by
    intro x k_arc idx hxb hxk hrx
    have hdisj_eq : ∀ k' : Fin m, x ∈ mvArcSet e hepos hm0 Se k' → k_arc = k' := fun k' hxk' => by
      by_contra hne
      exact Set.disjoint_left.mp (mvArcSet_disjoint he hepos hm0 Se hSe_range hne) hxk hxk'
    -- Reuse the exact ray-to-arc argument!
    have hray_one : ∀ (gi : Fin e.vertices.length) (u0 : ℝ) (k : Fin m)
        (hu0_0 : 0 < u0) (hu0_1 : u0 < 1) (hSe_k : Se k = (gi.val : ℝ) + u0)
        (hg_q : mvInterpolate (mvEdgeAt e.vertices hepos gi) u0 = q),
        ((∃ u, u0 < u ∧ u < 1 ∧ mvInterpolate (mvEdgeAt e.vertices hepos gi) u = x) →
          x ∈ mvArcSet e hepos hm0 Se k) ∧
        ((∃ u, 0 < u ∧ u < u0 ∧ mvInterpolate (mvEdgeAt e.vertices hepos gi) u = x) →
          x ∈ mvArcSet e hepos hm0 Se ⟨(k.val + m - 1) % m, Nat.mod_lt _ hm0⟩) := by
      intro gi u0 k hu0_0 hu0_1 hSe_k hg_q
      obtain ⟨rk, hrk_pos, hrk_plus, hrk_minus⟩ := mv_step_arc hm0 e he hepos Se hSe_range k
      constructor
      · rintro ⟨u, hu_gt, hu_lt, rfl⟩
        have hseg_ball : ∀ v ∈ Set.Ioc u0 u, mvInterpolate (mvEdgeAt e.vertices hepos gi) v ∈ Metric.ball q δ := by
          intro v ⟨hv1, hv2⟩
          have hs_eq : mvInterpolate (mvEdgeAt e.vertices hepos gi) v =
              mvInterpolate (q, mvInterpolate (mvEdgeAt e.vertices hepos gi) u) ((v - u0) / (u - u0)) := by
            rw [← hg_q]; unfold mvInterpolate
            have hne : u - u0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hu_gt)
            exact Prod.ext (by dsimp; field_simp [hne]; ring) (by dsimp; field_simp [hne]; ring)
          rw [hs_eq]
          have hpos_d : 0 < u - u0 := sub_pos.mpr hu_gt
          exact mvInterpolate_mem_ball (Metric.mem_ball_self hδ_pos) hxb
            (div_nonneg (by linarith) (le_of_lt hpos_d))
            ((div_le_one hpos_d).mpr (by linarith : v - u0 ≤ u - u0))
        have hseg_sub : mvInterpolate (mvEdgeAt e.vertices hepos gi) '' Set.Ioc u0 u ⊆
            mvTrace (mvClosedEdges e.vertices) \ {y | mvDoublePoint (mvClosedEdges e.vertices) y} := by
          rintro y ⟨v, ⟨hv1, hv2⟩, rfl⟩
          refine ⟨⟨_, by rw [mvClosedEdges_eq_map e.vertices hepos]; exact List.mem_map.mpr ⟨gi, List.mem_finRange gi, rfl⟩,
            v, by linarith, by linarith, rfl⟩, fun hdp => ?_⟩
          have hy_ne : mvInterpolate (mvEdgeAt e.vertices hepos gi) v ≠ q := fun heq =>
            ne_of_gt hv1 (mvInterpolate_inj (mvEdgeAt_ne e.vertices he.1 he.2.1 gi) (heq.trans hg_q.symm))
          have hnot : mvInterpolate (mvEdgeAt e.vertices hepos gi) v ∉ ((mvCrossings e).erase q : Set MVPlane) :=
            hball_q2 (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _)) (hseg_ball v ⟨hv1, hv2⟩))
          apply hnot; simp only [Finset.mem_coe, Finset.mem_erase, mem_mvCrossings_iff he]; exact ⟨hy_ne, hdp⟩
        have hconn : IsConnected (mvInterpolate (mvEdgeAt e.vertices hepos gi) '' Set.Ioc u0 u) :=
          (isConnected_Ioc hu_gt).image _ (by unfold mvInterpolate; fun_prop : Continuous (mvInterpolate _)).continuousOn
        let s_tiny := min rk ((u - u0) / 2)
        have hst_pos : 0 < s_tiny := lt_min hrk_pos (half_pos (sub_pos.mpr hu_gt))
        have hst_arc : mvInterpolate (mvEdgeAt e.vertices hepos gi) (u0 + s_tiny) ∈ mvArcSet e hepos hm0 Se k := by
          have h := hrk_plus s_tiny hst_pos (min_le_left _ _)
          have heq : Se k + s_tiny = (gi.val : ℝ) + (u0 + s_tiny) := by linarith
          rw [heq, mvCurve_on_edge e hepos gi (by linarith) (by linarith [min_le_right rk ((u - u0) / 2)])] at h; exact h
        exact connected_subset_mvArcSet he hepos hm0 Se hSe_range hconn hseg_sub
          ⟨u0 + s_tiny, ⟨by linarith, by linarith [min_le_right rk ((u - u0) / 2)]⟩, rfl⟩ hst_arc
          ⟨u, ⟨hu_gt, le_refl u⟩, rfl⟩
      · rintro ⟨u, hu_pos, hu_lt, rfl⟩
        have hseg_ball : ∀ v ∈ Set.Ico u u0, mvInterpolate (mvEdgeAt e.vertices hepos gi) v ∈ Metric.ball q δ := by
          intro v ⟨hv1, hv2⟩
          have hs_eq : mvInterpolate (mvEdgeAt e.vertices hepos gi) v =
              mvInterpolate (q, mvInterpolate (mvEdgeAt e.vertices hepos gi) u) ((u0 - v) / (u0 - u)) := by
            rw [← hg_q]; unfold mvInterpolate
            have hne : u0 - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt hu_lt)
            exact Prod.ext (by dsimp; field_simp [hne]; ring) (by dsimp; field_simp [hne]; ring)
          rw [hs_eq]
          have hpos_d : 0 < u0 - u := sub_pos.mpr hu_lt
          exact mvInterpolate_mem_ball (Metric.mem_ball_self hδ_pos) hxb
            (div_nonneg (by linarith) (le_of_lt hpos_d))
            ((div_le_one hpos_d).mpr (by linarith : u0 - v ≤ u0 - u))
        have hseg_sub : mvInterpolate (mvEdgeAt e.vertices hepos gi) '' Set.Ico u u0 ⊆
            mvTrace (mvClosedEdges e.vertices) \ {y | mvDoublePoint (mvClosedEdges e.vertices) y} := by
          rintro y ⟨v, ⟨hv1, hv2⟩, rfl⟩
          refine ⟨⟨_, by rw [mvClosedEdges_eq_map e.vertices hepos]; exact List.mem_map.mpr ⟨gi, List.mem_finRange gi, rfl⟩,
            v, by linarith, by linarith, rfl⟩, fun hdp => ?_⟩
          have hy_ne : mvInterpolate (mvEdgeAt e.vertices hepos gi) v ≠ q := fun heq =>
            ne_of_lt hv2 (mvInterpolate_inj (mvEdgeAt_ne e.vertices he.1 he.2.1 gi) (heq.trans hg_q.symm))
          have hnot : mvInterpolate (mvEdgeAt e.vertices hepos gi) v ∉ ((mvCrossings e).erase q : Set MVPlane) :=
            hball_q2 (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _)) (hseg_ball v ⟨hv1, hv2⟩))
          apply hnot; simp only [Finset.mem_coe, Finset.mem_erase, mem_mvCrossings_iff he]; exact ⟨hy_ne, hdp⟩
        have hconn : IsConnected (mvInterpolate (mvEdgeAt e.vertices hepos gi) '' Set.Ico u u0) :=
          (isConnected_Ico hu_lt).image _ (by unfold mvInterpolate; fun_prop : Continuous (mvInterpolate _)).continuousOn
        let s_tiny := min rk ((u0 - u) / 2)
        have hst_pos : 0 < s_tiny := lt_min hrk_pos (half_pos (sub_pos.mpr hu_lt))
        have hst_arc : mvInterpolate (mvEdgeAt e.vertices hepos gi) (u0 - s_tiny) ∈
            mvArcSet e hepos hm0 Se ⟨(k.val + m - 1) % m, Nat.mod_lt _ hm0⟩ := by
          have h := hrk_minus s_tiny hst_pos (min_le_left _ _)
          have heq : Se k - s_tiny = (gi.val : ℝ) + (u0 - s_tiny) := by linarith
          rw [heq, mvCurve_on_edge e hepos gi (by linarith [min_le_right rk ((u0 - u) / 2)]) (by linarith)] at h; exact h
        exact connected_subset_mvArcSet he hepos hm0 Se hSe_range hconn hseg_sub
          ⟨u0 - s_tiny, ⟨by linarith [min_le_right rk ((u0 - u) / 2)], by linarith⟩, rfl⟩ hst_arc
          ⟨u, ⟨le_refl u, hu_lt⟩, rfl⟩
    fin_cases idx
    · exact hdisj_eq k₁ ((hray_one gi1 u1 k₁ hu1_0 hu1_1 hSe_k1 hg1_q).1 hrx)
    · exact hdisj_eq k₂ ((hray_one gi2 u2 k₂ hu2_0 hu2_1 hSe_k2 hg2_q).1 hrx)
    · exact hdisj_eq _ ((hray_one gi1 u1 k₁ hu1_0 hu1_1 hSe_k1 hg1_q).2 hrx)
    · exact hdisj_eq _ ((hray_one gi2 u2 k₂ hu2_0 hu2_1 hSe_k2 hg2_q).2 hrx)
  rcases hc13_opp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨k₁, hk1_q, Or.inl ⟨hray_arc_eq _ _ ⟨2, by decide⟩ hfa3_ball hfa3_in_πjp hc3,
                               hray_arc_eq _ _ ⟨0, by decide⟩ hfa1_ball hfa1_in_πj hc1⟩⟩
  · exact ⟨k₁, hk1_q, Or.inr ⟨hray_arc_eq _ _ ⟨0, by decide⟩ hfa3_ball hfa3_in_πjp hc3,
                               hray_arc_eq _ _ ⟨2, by decide⟩ hfa1_ball hfa1_in_πj hc1⟩⟩
  · exact ⟨k₂, hk2_q, Or.inl ⟨hray_arc_eq _ _ ⟨3, by decide⟩ hfa3_ball hfa3_in_πjp hc3,
                               hray_arc_eq _ _ ⟨1, by decide⟩ hfa1_ball hfa1_in_πj hc1⟩⟩
  · exact ⟨k₂, hk2_q, Or.inr ⟨hray_arc_eq _ _ ⟨1, by decide⟩ hfa3_ball hfa3_in_πjp hc3,
                               hray_arc_eq _ _ ⟨3, by decide⟩ hfa1_ball hfa1_in_πj hc1⟩⟩

private lemma mvInvariant_eq_of_isotopy {d e : MVDiagram} (hd : d.Valid) (he : e.Valid)
    (hiso : mvIsotopy d e) : mvInvariant d = mvInvariant e := by
  rcases hiso with ⟨h, _, _, _, himg, hlab⟩
  let f := h ⟨1, by norm_num⟩
  have hdp_iff : ∀ p, mvDoublePoint (mvClosedEdges e.vertices) (f p) ↔ mvDoublePoint (mvClosedEdges d.vertices) p := by
    intro p
    rw [← he.2.2.2.2 (f p), ← hd.2.2.2.2 p, hlab p]
  have hf_cross : (mvCrossings d).image f = mvCrossings e := by
    ext q
    simp only [Finset.mem_image, mem_mvCrossings_iff hd, mem_mvCrossings_iff he]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact (hdp_iff p).mpr hp
    · intro hq; refine ⟨f.symm q, ?_, f.apply_symm_apply q⟩
      rw [← hdp_iff, f.apply_symm_apply]; exact hq
  have hcard_eq : (mvCrossings d).card = (mvCrossings e).card := by
    rw [← hf_cross, Finset.card_image_of_injective _ f.injective]
  by_cases hsmall : (mvCrossings d).card ≤ 1
  · rw [mvInvariant_eq_zero_of_card_le_one hsmall,
        mvInvariant_eq_zero_of_card_le_one (hcard_eq ▸ hsmall)]
  · have h2 : 2 ≤ (mvCrossings d).card := by omega
    let m := 2 * (mvCrossings d).card
    have hm4 : 4 ≤ m := by omega
    have hm0 : 0 < m := by omega
    haveI : NeZero m := ⟨by omega⟩
    have hdpos : 0 < d.vertices.length := by have := hd.1; omega
    have hepos : 0 < e.vertices.length := by have := he.1; omega
    have hcard_d : (mvPassSet d hd).card = m := mvPassSet_card hd
    have hcard_e : (mvPassSet e he).card = m := by rw [mvPassSet_card he, ← hcard_eq]
    let Sd : Fin m ↪o ℝ := (mvPassSet d hd).orderEmbOfFin hcard_d
    let Se : Fin m ↪o ℝ := (mvPassSet e he).orderEmbOfFin hcard_e
    have hSd_range : Set.range Sd = (mvPassSet d hd : Set ℝ) := Finset.range_orderEmbOfFin _ _
    have hSe_range : Set.range Se = (mvPassSet e he : Set ℝ) := Finset.range_orderEmbOfFin _ _
    have hSd_mem : ∀ j, Sd j ∈ mvPassSet d hd := fun j => by
      have : Sd j ∈ Set.range Sd := ⟨j, rfl⟩; rw [hSd_range] at this; exact this
    have hSe_mem : ∀ j, Se j ∈ mvPassSet e he := fun j => by
      have : Se j ∈ Set.range Se := ⟨j, rfl⟩; rw [hSe_range] at this; exact this
    -- f maps T_d  D_d onto T_e  D_e
    have himg_diff : f '' (mvTrace (mvClosedEdges d.vertices) \ {p | mvDoublePoint (mvClosedEdges d.vertices) p}) =
        mvTrace (mvClosedEdges e.vertices) \ {q | mvDoublePoint (mvClosedEdges e.vertices) q} := by
      ext q
      simp only [Set.mem_image, Set.mem_diff, Set.mem_setOf_eq]
      constructor
      · rintro ⟨p, ⟨hptr, hpndp⟩, rfl⟩
        exact ⟨by rw [← himg]; exact ⟨p, hptr, rfl⟩, fun h => hpndp ((hdp_iff p).mp h)⟩
      · rintro ⟨hqtr, hqndp⟩
        rw [← himg] at hqtr
        rcases hqtr with ⟨p, hptr, rfl⟩
        exact ⟨p, ⟨hptr, fun h => hqndp ((hdp_iff p).mpr h)⟩, rfl⟩
    -- Build bijection π : Fin m → Fin m with f '' arcSet d j = arcSet e (π j)
    have hπ_ex : ∀ j : Fin m, ∃ k : Fin m,
        f '' mvArcSet d hdpos hm0 Sd j = mvArcSet e hepos hm0 Se k := by
      intro j
      have hconn_d := mvArcSet_connected hd hdpos hm0 Sd hSd_mem j
      have hconn_img : IsConnected (f '' mvArcSet d hdpos hm0 Sd j) := hconn_d.image f f.continuous.continuousOn
      have hsub_diff : f '' mvArcSet d hdpos hm0 Sd j ⊆
          mvTrace (mvClosedEdges e.vertices) \ {q | mvDoublePoint (mvClosedEdges e.vertices) q} := by
        rw [← himg_diff]; exact Set.image_mono (mvArcSet_subset_diff hd hdpos hm0 Sd hSd_range j)
      obtain ⟨y, hy⟩ := hconn_img.nonempty
      have hy_u : y ∈ ⋃ k : Fin m, mvArcSet e hepos hm0 Se k := by
        rw [mvArcSet_cover he hepos hm0 Se hSe_range]; exact hsub_diff hy
      rcases Set.mem_iUnion.mp hy_u with ⟨k, hyk⟩
      have hsub1 : f '' mvArcSet d hdpos hm0 Sd j ⊆ mvArcSet e hepos hm0 Se k :=
        connected_subset_mvArcSet he hepos hm0 Se hSe_range hconn_img hsub_diff hy hyk
      -- Reverse direction via f.symm
      have hconn_e := mvArcSet_connected he hepos hm0 Se hSe_mem k
      have hconn_symm : IsConnected (f.symm '' mvArcSet e hepos hm0 Se k) :=
        hconn_e.image f.symm f.symm.continuous.continuousOn
      have hsub_symm_diff : f.symm '' mvArcSet e hepos hm0 Se k ⊆
          mvTrace (mvClosedEdges d.vertices) \ {p | mvDoublePoint (mvClosedEdges d.vertices) p} := by
        rintro p ⟨q, hqk, rfl⟩
        have hq := mvArcSet_subset_diff he hepos hm0 Se hSe_range k hqk
        rw [← himg_diff] at hq
        rcases hq with ⟨p', hp', hfp'⟩
        have : f.symm (f p') = p' := f.symm_apply_apply p'
        rwa [← hfp', this]
      rcases hy with ⟨x, hxj, rfl⟩
      have hsub2 : f.symm '' mvArcSet e hepos hm0 Se k ⊆ mvArcSet d hdpos hm0 Sd j :=
        connected_subset_mvArcSet hd hdpos hm0 Sd hSd_range hconn_symm hsub_symm_diff
          ⟨f x, hyk, f.symm_apply_apply x⟩ hxj
      refine ⟨k, Set.Subset.antisymm hsub1 ?_⟩
      intro z hzk
      have hz_d : f.symm z ∈ mvArcSet d hdpos hm0 Sd j := hsub2 ⟨z, hzk, rfl⟩
      exact ⟨f.symm z, hz_d, f.apply_symm_apply z⟩
    let π : Fin m → Fin m := fun j => Classical.choose (hπ_ex j)
    have hπ : ∀ j : Fin m, f '' mvArcSet d hdpos hm0 Sd j = mvArcSet e hepos hm0 Se (π j) :=
      fun j => Classical.choose_spec (hπ_ex j)
    have hπ_inj : Function.Injective π := by
      intro j₁ j₂ hpi
      by_contra hne
      have hdisj := mvArcSet_disjoint hd hdpos hm0 Sd hSd_range hne
      have hne_ne := (mvArcSet_connected hd hdpos hm0 Sd hSd_mem j₁).nonempty
      obtain ⟨x, hx1⟩ := hne_ne
      have hfx : f x ∈ mvArcSet e hepos hm0 Se (π j₂) := by rw [← hpi, ← hπ j₁]; exact ⟨x, hx1, rfl⟩
      rw [← hπ j₂] at hfx
      rcases hfx with ⟨y, hy2, hfy⟩
      exact Set.disjoint_left.mp hdisj hx1 (f.injective hfy ▸ hy2)
    have hπ_bij : Function.Bijective π := Finite.injective_iff_bijective.mp hπ_inj
    -- Lift π to ZMod m
    let toZ : Fin m → ZMod m := fun j => (j.val : ZMod m)
    let fromZ : ZMod m → Fin m := fun z => ⟨z.val, ZMod.val_lt z⟩
    have htf : ∀ j : Fin m, fromZ (toZ j) = j := fun j => Fin.ext (ZMod.val_natCast_of_lt j.isLt)
    have hft : ∀ z : ZMod m, toZ (fromZ z) = z := fun z => ZMod.natCast_zmod_val z
    let πZ : ZMod m → ZMod m := fun z => toZ (π (fromZ z))
    have hπZ_bij : Function.Bijective πZ := by
      constructor
      · intro z1 z2 h
        have h1 : π (fromZ z1) = π (fromZ z2) := by
          have := congrArg fromZ h; dsimp [πZ] at this; rwa [htf, htf] at this
        have h2 := hπ_inj h1
        rw [← hft z1, ← hft z2, h2]
      · intro w
        obtain ⟨j, hj⟩ := hπ_bij.2 (fromZ w)
        exact ⟨toZ j, by dsimp [πZ]; rw [htf, hj, hft]⟩
    -- Use homeo_preserves_opposite_arcs to get adjacency of πZ and passage correspondence!
    have hopp : ∀ j : Fin m, ∃ k : Fin m, mvCurve e hepos (Se k) = f (mvCurve d hdpos (Sd j)) ∧
        ((πZ (toZ j - 1) = toZ k - 1 ∧ πZ (toZ j) = toZ k) ∨
         (πZ (toZ j - 1) = toZ k ∧ πZ (toZ j) = toZ k - 1)) := by
      intro j
      obtain ⟨k, hkq, hpair⟩ := homeo_preserves_opposite_arcs hd he hdpos hepos hm4 Sd hSd_range Se hSe_range
        f himg hdp_iff π hπ j
      have hprev_eq : ∀ i : Fin m, toZ ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm0⟩ = toZ i - 1 := fun i => by
        dsimp [toZ]
        rw [ZMod.natCast_mod]
        have hi : i.val + m - 1 + 1 = i.val + m := by omega
        have hcast : (((i.val + m - 1 + 1 : ℕ)) : ZMod m) = ((i.val + m : ℕ) : ZMod m) := by rw [hi]
        push_cast at hcast; rw [ZMod.natCast_self, add_zero] at hcast
        calc ((i.val + m - 1 : ℕ) : ZMod m) = ((i.val + m - 1 : ℕ) : ZMod m) + 1 - 1 := by ring
          _ = (i.val : ZMod m) - 1 := by rw [hcast]
      refine ⟨k, hkq, ?_⟩
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        have hz1 : πZ (toZ j - 1) = toZ k - 1 := by
          rw [← hprev_eq j]; dsimp [πZ]; rw [htf, h1, hprev_eq k]
        have hz2 : πZ (toZ j) = toZ k := by dsimp [πZ]; rw [htf, h2]
        exact ⟨hz1, hz2⟩
      · right
        have hz1 : πZ (toZ j - 1) = toZ k := by
          rw [← hprev_eq j]; dsimp [πZ]; rw [htf, h1]
        have hz2 : πZ (toZ j) = toZ k - 1 := by dsimp [πZ]; rw [htf, h2, hprev_eq k]
        exact ⟨hz1, hz2⟩
    have hadj : ∀ z : ZMod m, πZ (z + 1) = πZ z + 1 ∨ πZ (z + 1) = πZ z - 1 := by
      intro z
      obtain ⟨k, _, hpair⟩ := hopp (fromZ (z + 1))
      rw [hft] at hpair
      have hsub : z + 1 - 1 = z := by ring
      rw [hsub] at hpair
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [h1, h2]; ring
      · right; rw [h1, h2]
    have h2_ne_0 : (2 : ZMod m) ≠ 0 := by
      intro h2
      have hdiv : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp (by simpa using h2)
      have := Nat.le_of_dvd (by decide) hdiv
      omega
    -- By zmod_adj_bijection, πZ is either z ↦ c + z or z ↦ c - z!
    have haff := zmod_adj_bijection (by omega) πZ hπZ_bij hadj
    -- Extract the passage map σ : Fin m → Fin m of the form c + j or c - j!
    have hσ_ex : ∃ (c : ZMod m) (sgn : Bool),
        let σ : Fin m → Fin m := fun i =>
          ⟨(if sgn then c + (i.val : ZMod m) else c - (i.val : ZMod m)).val, ZMod.val_lt _⟩
        ∀ j : Fin m, mvCurve e hepos (Se (σ j)) = f (mvCurve d hdpos (Sd j)) := by
      rcases haff with hplus | hminus
      · refine ⟨πZ 0, true, fun j => ?_⟩
        obtain ⟨k, hkq, hpair⟩ := hopp j
        have hk_eq : toZ k = πZ 0 + toZ j := by
          rcases hpair with ⟨_, h2⟩ | ⟨h1, h2⟩
          · rw [← h2, hplus]
          · exfalso
            have h1' : πZ 0 + (toZ j - 1) = toZ k := (hplus (toZ j - 1)).symm.trans h1
            have h2' : πZ 0 + toZ j = toZ k - 1 := (hplus (toZ j)).symm.trans h2
            have : (2 : ZMod m) = 0 := by
              have hdiff : (πZ 0 + (toZ j - 1)) - (πZ 0 + toZ j) = toZ k - (toZ k - 1) := by rw [h1', h2']
              calc (2 : ZMod m) = (toZ k - (toZ k - 1)) - ((πZ 0 + (toZ j - 1)) - (πZ 0 + toZ j)) := by ring
                _ = 0 := by rw [hdiff]; ring
            exact h2_ne_0 this
        have hfin_eq : (⟨(πZ 0 + (j.val : ZMod m)).val, ZMod.val_lt _⟩ : Fin m) = k := by
          rw [← htf k, hk_eq]
        simpa [hfin_eq] using hkq
      · refine ⟨πZ 0 + 1, false, fun j => ?_⟩
        obtain ⟨k, hkq, hpair⟩ := hopp j
        have hk_eq : toZ k = (πZ 0 + 1) - toZ j := by
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, _⟩
          · exfalso
            have h1' : πZ 0 - (toZ j - 1) = toZ k - 1 := (hminus (toZ j - 1)).symm.trans h1
            have h2' : πZ 0 - toZ j = toZ k := (hminus (toZ j)).symm.trans h2
            have : (2 : ZMod m) = 0 := by
              have hdiff : (πZ 0 - (toZ j - 1)) - (πZ 0 - toZ j) = (toZ k - 1) - toZ k := by rw [h1', h2']
              calc (2 : ZMod m) = ((πZ 0 - (toZ j - 1)) - (πZ 0 - toZ j)) - ((toZ k - 1) - toZ k) := by ring
                _ = 0 := by rw [hdiff]; ring
            exact h2_ne_0 this
          · rw [← h1, hminus]; ring
        have hfin_eq : (⟨((πZ 0 + 1) - (j.val : ZMod m)).val, ZMod.val_lt _⟩ : Fin m) = k := by
          rw [← htf k, hk_eq]
        simpa [hfin_eq] using hkq
    obtain ⟨c, sgn, hσ⟩ := hσ_ex
    let σ : Fin m → Fin m := fun i =>
      ⟨(if sgn then c + (i.val : ZMod m) else c - (i.val : ZMod m)).val, ZMod.val_lt _⟩
    have hσ_inj : Function.Injective σ := by
      intro i₁ i₂ heq
      have hv := congrArg Fin.val heq
      dsimp [σ] at hv
      have hz := ZMod.val_injective m hv
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte] at hz
        have hcast : (i₁.val : ZMod m) = (i₂.val : ZMod m) := by
          have : c - (i₁.val : ZMod m) = c - (i₂.val : ZMod m) := hz
          calc (i₁.val : ZMod m) = c - (c - (i₁.val : ZMod m)) := by ring
            _ = c - (c - (i₂.val : ZMod m)) := by rw [this]
            _ = (i₂.val : ZMod m) := by ring
        have := congrArg ZMod.val hcast
        rw [ZMod.val_natCast_of_lt i₁.isLt, ZMod.val_natCast_of_lt i₂.isLt] at this
        exact Fin.ext this
      · simp only [↓reduceIte] at hz
        have hcast : (i₁.val : ZMod m) = (i₂.val : ZMod m) := add_left_cancel hz
        have := congrArg ZMod.val hcast
        rw [ZMod.val_natCast_of_lt i₁.isLt, ZMod.val_natCast_of_lt i₂.isLt] at this
        exact Fin.ext this
    -- Express interlaces in terms of idxInterlaces on Fin m!
    have hinter_iff_idx : ∀ (x : MVDiagram) (hx : x.Valid) (hxpos : 0 < x.vertices.length)
        (S : Fin m ↪o ℝ) (hS_range : Set.range S = (mvPassSet x hx : Set ℝ))
        (p q : MVPlane) (hp : mvDoublePoint (mvClosedEdges x.vertices) p)
        (hq : mvDoublePoint (mvClosedEdges x.vertices) q)
        (a₁ a₂ b₁ b₂ : Fin m),
        a₁ < a₂ → b₁ < b₂ →
        mvCurve x hxpos (S a₁) = p → mvCurve x hxpos (S a₂) = p →
        mvCurve x hxpos (S b₁) = q → mvCurve x hxpos (S b₂) = q →
        (interlaces x p q ↔ idxInterlaces a₁ a₂ b₁ b₂) := by
      intro x hx hxpos S hS_range p q hp hq a₁ a₂ b₁ b₂ ha hb hpa1 hpa2 hqb1 hqb2
      have hpass_of_idx : ∀ (idx : Fin m), ∃ a : Fin x.vertices.length × ℝ,
          isPassage x hxpos (mvCurve x hxpos (S idx)) a ∧ S idx = (a.1.val : ℝ) + a.2 := by
        intro idx
        have hmem : S idx ∈ mvPassSet x hx := by
          have : S idx ∈ Set.range S := ⟨idx, rfl⟩; rw [hS_range] at this; exact this
        obtain ⟨hico, hdp⟩ := (mem_mvPassSet_iff hx (S idx)).mp hmem
        have hfl0 : 0 ≤ Int.floor (S idx) := Int.floor_nonneg.mpr hico.1
        have hfln : (Int.floor (S idx)).toNat < x.vertices.length := by
          have : (Int.floor (S idx) : ℝ) < x.vertices.length := lt_of_le_of_lt (Int.floor_le _) hico.2
          have h1 : Int.floor (S idx) < (x.vertices.length : ℤ) := by exact_mod_cast this
          omega
        let ei : Fin x.vertices.length := ⟨(Int.floor (S idx)).toNat, hfln⟩
        let t : ℝ := S idx - Int.floor (S idx)
        have ht0 : 0 ≤ t := sub_nonneg.mpr (Int.floor_le _)
        have ht1 : t < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
        have hs_eq : S idx = (ei.val : ℝ) + t := by
          have : (ei.val : ℝ) = (Int.floor (S idx) : ℝ) := by dsimp [ei]; exact_mod_cast Int.toNat_of_nonneg hfl0
          rw [this]; exact (Int.floor_add_fract _).symm
        have hcur : mvCurve x hxpos (S idx) = mvInterpolate (mvEdgeAt x.vertices hxpos ei) t := by
          rw [hs_eq, mvCurve_on_edge x hxpos ei ht0 ht1]
        have ht_pos : 0 < t := by
          rcases eq_or_lt_of_le ht0 with ht0' | ht_pos
          · exfalso
            have hv : mvCurve x hxpos (S idx) = x.vertices[ei] := by
              rw [hcur, ← ht0']; unfold mvInterpolate mvEdgeAt; exact Prod.ext (by simp) (by simp)
            rcases hdp with ⟨e1, he1, _, _, _, hi1, _⟩
            rw [hv] at hi1; exact hx.2.2.1 x.vertices[ei] (List.getElem_mem _) e1 he1 hi1
          · exact ht_pos
        exact ⟨(ei, t), ⟨ht_pos, ht1, hcur.symm⟩, hs_eq⟩
      obtain ⟨pa1, hpa1_p, hsa1⟩ := hpass_of_idx a₁; rw [hpa1] at hpa1_p
      obtain ⟨pa2, hpa2_p, hsa2⟩ := hpass_of_idx a₂; rw [hpa2] at hpa2_p
      obtain ⟨pb1, hpb1_p, hsb1⟩ := hpass_of_idx b₁; rw [hqb1] at hpb1_p
      obtain ⟨pb2, hpb2_p, hsb2⟩ := hpass_of_idx b₂; rw [hqb2] at hpb2_p
      have hplt_iff : ∀ {u v : Fin x.vertices.length × ℝ},
          0 < u.2 → u.2 < 1 → 0 < v.2 → v.2 < 1 →
          (passLt u v ↔ (u.1.val : ℝ) + u.2 < (v.1.val : ℝ) + v.2) := by
        intro u v hu0 hu1 hv0 hv1
        constructor
        · rintro (h | ⟨h1, h2⟩)
          · have : (u.1.val : ℝ) + 1 ≤ (v.1.val : ℝ) := by exact_mod_cast h
            linarith
          · rw [h1]; linarith
        · intro hlt
          rcases lt_trichotomy u.1 v.1 with h | h | h
          · exact Or.inl h
          · rw [h] at hlt; exact Or.inr ⟨h, by linarith⟩
          · exfalso
            have : (v.1.val : ℝ) + 1 ≤ (u.1.val : ℝ) := by exact_mod_cast h
            linarith
      have hpa_lt : passLt pa1 pa2 :=
        (hplt_iff hpa1_p.1 hpa1_p.2.1 hpa2_p.1 hpa2_p.2.1).mpr (by rw [← hsa1, ← hsa2]; exact S.strictMono ha)
      have hpb_lt : passLt pb1 pb2 :=
        (hplt_iff hpb1_p.1 hpb1_p.2.1 hpb2_p.1 hpb2_p.2.1).mpr (by rw [← hsb1, ← hsb2]; exact S.strictMono hb)
      have hp_uniq : ∀ u, isPassage x hxpos p u ↔ u = pa1 ∨ u = pa2 := by
        obtain ⟨u1, u2, hu12, hiff⟩ := valid_doublePoint_passages hx hp
        have h1 := (hiff pa1).mp hpa1_p; have h2 := (hiff pa2).mp hpa2_p
        have hne : pa1 ≠ pa2 := fun h => passLt_asymm hpa_lt (h ▸ hpa_lt)
        have hpair : u1 = pa1 ∧ u2 = pa2 := by
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact absurd (h1.trans h2.symm) hne
          · exact ⟨h1.symm, h2.symm⟩
          · exact absurd hu12 (passLt_asymm (h1 ▸ h2 ▸ hpa_lt))
          · exact absurd (h1.trans h2.symm) hne
        rw [← hpair.1, ← hpair.2]; exact hiff
      have hq_uniq : ∀ u, isPassage x hxpos q u ↔ u = pb1 ∨ u = pb2 := by
        obtain ⟨u1, u2, hu12, hiff⟩ := valid_doublePoint_passages hx hq
        have h1 := (hiff pb1).mp hpb1_p; have h2 := (hiff pb2).mp hpb2_p
        have hne : pb1 ≠ pb2 := fun h => passLt_asymm hpb_lt (h ▸ hpb_lt)
        have hpair : u1 = pb1 ∧ u2 = pb2 := by
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact absurd (h1.trans h2.symm) hne
          · exact ⟨h1.symm, h2.symm⟩
          · exact absurd hu12 (passLt_asymm (h1 ▸ h2 ▸ hpb_lt))
          · exact absurd (h1.trans h2.symm) hne
        rw [← hpair.1, ← hpair.2]; exact hiff
      constructor
      · rintro ⟨_, u1, u2, v1, v2, hu1, hu2, hv1, hv2, hu12, hv12, hor⟩
        have hu_eq : u1 = pa1 ∧ u2 = pa2 := by
          rcases (hp_uniq u1).mp hu1 with rfl | rfl <;> rcases (hp_uniq u2).mp hu2 with rfl | rfl
          · exact absurd hu12 (passLt_asymm hu12)
          · exact ⟨rfl, rfl⟩
          · exact absurd hu12 (passLt_asymm hpa_lt)
          · exact absurd hu12 (passLt_asymm hu12)
        have hv_eq : v1 = pb1 ∧ v2 = pb2 := by
          rcases (hq_uniq v1).mp hv1 with rfl | rfl <;> rcases (hq_uniq v2).mp hv2 with rfl | rfl
          · exact absurd hv12 (passLt_asymm hv12)
          · exact ⟨rfl, rfl⟩
          · exact absurd hv12 (passLt_asymm hpb_lt)
          · exact absurd hv12 (passLt_asymm hv12)
        rcases hu_eq with ⟨rfl, rfl⟩; rcases hv_eq with ⟨rfl, rfl⟩
        unfold idxInterlaces
        rcases hor with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · left
          refine ⟨S.lt_iff_lt.mp (by rw [hsa1, hsb1]; exact (hplt_iff hpa1_p.1 hpa1_p.2.1 hpb1_p.1 hpb1_p.2.1).mp h1),
                  S.lt_iff_lt.mp (by rw [hsb1, hsa2]; exact (hplt_iff hpb1_p.1 hpb1_p.2.1 hpa2_p.1 hpa2_p.2.1).mp h2),
                  S.lt_iff_lt.mp (by rw [hsa2, hsb2]; exact (hplt_iff hpa2_p.1 hpa2_p.2.1 hpb2_p.1 hpb2_p.2.1).mp h3)⟩
        · right
          refine ⟨S.lt_iff_lt.mp (by rw [hsb1, hsa1]; exact (hplt_iff hpb1_p.1 hpb1_p.2.1 hpa1_p.1 hpa1_p.2.1).mp h1),
                  S.lt_iff_lt.mp (by rw [hsa1, hsb2]; exact (hplt_iff hpa1_p.1 hpa1_p.2.1 hpb2_p.1 hpb2_p.2.1).mp h2),
                  S.lt_iff_lt.mp (by rw [hsb2, hsa2]; exact (hplt_iff hpb2_p.1 hpb2_p.2.1 hpa2_p.1 hpa2_p.2.1).mp h3)⟩
      · intro hidx
        refine ⟨hxpos, pa1, pa2, pb1, pb2, hpa1_p, hpa2_p, hpb1_p, hpb2_p, hpa_lt, hpb_lt, ?_⟩
        rcases hidx with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · left
          refine ⟨(hplt_iff hpa1_p.1 hpa1_p.2.1 hpb1_p.1 hpb1_p.2.1).mpr (by rw [← hsa1, ← hsb1]; exact S.strictMono h1),
                  (hplt_iff hpb1_p.1 hpb1_p.2.1 hpa2_p.1 hpa2_p.2.1).mpr (by rw [← hsb1, ← hsa2]; exact S.strictMono h2),
                  (hplt_iff hpa2_p.1 hpa2_p.2.1 hpb2_p.1 hpb2_p.2.1).mpr (by rw [← hsa2, ← hsb2]; exact S.strictMono h3)⟩
        · right
          refine ⟨(hplt_iff hpb1_p.1 hpb1_p.2.1 hpa1_p.1 hpa1_p.2.1).mpr (by rw [← hsb1, ← hsa1]; exact S.strictMono h1),
                  (hplt_iff hpa1_p.1 hpa1_p.2.1 hpb2_p.1 hpb2_p.2.1).mpr (by rw [← hsa1, ← hsb2]; exact S.strictMono h2),
                  (hplt_iff hpb2_p.1 hpb2_p.2.1 hpa2_p.1 hpa2_p.2.1).mpr (by rw [← hsb2, ← hsa2]; exact S.strictMono h3)⟩
    -- Final bijection on mvInvariant sums using f!
    unfold mvInvariant
    have hD1 : ((mvCrossings d).filter (fun p => d.label p = some 1)).image f =
        (mvCrossings e).filter (fun q => e.label q = some 1) := by
      ext q; simp only [Finset.mem_image, Finset.mem_filter, mem_mvCrossings_iff hd, mem_mvCrossings_iff he]
      constructor
      · rintro ⟨p, ⟨hp, hl⟩, rfl⟩; exact ⟨(hdp_iff p).mpr hp, by rw [hlab p]; exact hl⟩
      · rintro ⟨hq, hl⟩; refine ⟨f.symm q, ⟨?_, ?_⟩, f.apply_symm_apply q⟩
        · rw [← hdp_iff, f.apply_symm_apply]; exact hq
        · rw [← hlab, f.apply_symm_apply]; exact hl
    have hD2 : ((mvCrossings d).filter (fun p => d.label p = some 2)).image f =
        (mvCrossings e).filter (fun q => e.label q = some 2) := by
      ext q; simp only [Finset.mem_image, Finset.mem_filter, mem_mvCrossings_iff hd, mem_mvCrossings_iff he]
      constructor
      · rintro ⟨p, ⟨hp, hl⟩, rfl⟩; exact ⟨(hdp_iff p).mpr hp, by rw [hlab p]; exact hl⟩
      · rintro ⟨hq, hl⟩; refine ⟨f.symm q, ⟨?_, ?_⟩, f.apply_symm_apply q⟩
        · rw [← hdp_iff, f.apply_symm_apply]; exact hq
        · rw [← hlab, f.apply_symm_apply]; exact hl
    rw [← hD1, ← hD2, Finset.sum_image (fun _ _ _ _ h => f.injective h)]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_image (fun _ _ _ _ h => f.injective h)]
    refine Finset.sum_congr rfl fun q hq => ?_
    simp only [Finset.mem_filter, mem_mvCrossings_iff hd] at hp hq
    have hpq : p ≠ q := fun heq => by rw [heq, hq.2] at hp; exact absurd hp.2 (by decide)
    -- Get the two indices in Sd for p and q
    have hget2 : ∀ r, mvDoublePoint (mvClosedEdges d.vertices) r →
        ∃ i₁ i₂ : Fin m, i₁ < i₂ ∧ mvCurve d hdpos (Sd i₁) = r ∧ mvCurve d hdpos (Sd i₂) = r := by
      intro r hr
      obtain ⟨a₁, a₂, ha12, ha_iff⟩ := valid_doublePoint_passages hd hr
      have ha1 := (ha_iff a₁).mpr (Or.inl rfl); have ha2 := (ha_iff a₂).mpr (Or.inr rfl)
      have h1 : (a₁.1.val : ℝ) + a₁.2 ∈ Set.range Sd := by
        rw [hSd_range]; refine (mem_mvPassSet_iff hd _).mpr ⟨⟨by linarith [ha1.1], by
          have hle : (a₁.1.val : ℝ) + 1 ≤ d.vertices.length := by exact_mod_cast a₁.1.isLt
          linarith [ha1.2.1]⟩, ?_⟩
        rw [mvCurve_on_edge d hdpos a₁.1 (le_of_lt ha1.1) ha1.2.1, ha1.2.2]; exact hr
      have h2 : (a₂.1.val : ℝ) + a₂.2 ∈ Set.range Sd := by
        rw [hSd_range]; refine (mem_mvPassSet_iff hd _).mpr ⟨⟨by linarith [ha2.1], by
          have hle : (a₂.1.val : ℝ) + 1 ≤ d.vertices.length := by exact_mod_cast a₂.1.isLt
          linarith [ha2.2.1]⟩, ?_⟩
        rw [mvCurve_on_edge d hdpos a₂.1 (le_of_lt ha2.1) ha2.2.1, ha2.2.2]; exact hr
      rcases h1 with ⟨i₁, hi1⟩; rcases h2 with ⟨i₂, hi2⟩
      have hlt : Sd i₁ < Sd i₂ := by
        rw [hi1, hi2]
        rcases ha12 with hlt1 | ⟨heq1, hlt2⟩
        · have hle : (a₁.1.val : ℝ) + 1 ≤ (a₂.1.val : ℝ) := by exact_mod_cast hlt1
          linarith [ha1.2.1, ha2.1]
        · rw [heq1]; linarith
      exact ⟨i₁, i₂, Sd.lt_iff_lt.mp hlt,
        by rw [hi1, mvCurve_on_edge d hdpos a₁.1 (le_of_lt ha1.1) ha1.2.1, ha1.2.2],
        by rw [hi2, mvCurve_on_edge d hdpos a₂.1 (le_of_lt ha2.1) ha2.2.1, ha2.2.2]⟩
    obtain ⟨a₁, a₂, ha, hpa1, hpa2⟩ := hget2 p hp.1
    obtain ⟨b₁, b₂, hb, hqb1, hqb2⟩ := hget2 q hq.1
    have hab1 : a₁ ≠ b₁ := fun h => hpq (hpa1.symm.trans (by rw [h]; exact hqb1))
    have hab2 : a₁ ≠ b₂ := fun h => hpq (hpa1.symm.trans (by rw [h]; exact hqb2))
    have hab3 : a₂ ≠ b₁ := fun h => hpq (hpa2.symm.trans (by rw [h]; exact hqb1))
    have hab4 : a₂ ≠ b₂ := fun h => hpq (hpa2.symm.trans (by rw [h]; exact hqb2))
    have hmin_lt_a : min (σ a₁) (σ a₂) < max (σ a₁) (σ a₂) :=
      lt_of_le_of_ne (min_le_max) (fun h => ne_of_lt ha (hσ_inj (by
        rcases le_total (σ a₁) (σ a₂) with hle | hle
        · rwa [min_eq_left hle, max_eq_right hle] at h
        · exact (by rwa [min_eq_right hle, max_eq_left hle] at h : σ a₂ = σ a₁).symm)))
    have hmin_lt_b : min (σ b₁) (σ b₂) < max (σ b₁) (σ b₂) :=
      lt_of_le_of_ne (min_le_max) (fun h => ne_of_lt hb (hσ_inj (by
        rcases le_total (σ b₁) (σ b₂) with hle | hle
        · rwa [min_eq_left hle, max_eq_right hle] at h
        · exact (by rwa [min_eq_right hle, max_eq_left hle] at h : σ b₂ = σ b₁).symm)))
    have hcur_ea1 : mvCurve e hepos (Se (min (σ a₁) (σ a₂))) = f p := by
      rcases le_total (σ a₁) (σ a₂) with hle | hle
      · rw [min_eq_left hle, hσ a₁, hpa1]
      · rw [min_eq_right hle, hσ a₂, hpa2]
    have hcur_ea2 : mvCurve e hepos (Se (max (σ a₁) (σ a₂))) = f p := by
      rcases le_total (σ a₁) (σ a₂) with hle | hle
      · rw [max_eq_right hle, hσ a₂, hpa2]
      · rw [max_eq_left hle, hσ a₁, hpa1]
    have hcur_eb1 : mvCurve e hepos (Se (min (σ b₁) (σ b₂))) = f q := by
      rcases le_total (σ b₁) (σ b₂) with hle | hle
      · rw [min_eq_left hle, hσ b₁, hqb1]
      · rw [min_eq_right hle, hσ b₂, hqb2]
    have hcur_eb2 : mvCurve e hepos (Se (max (σ b₁) (σ b₂))) = f q := by
      rcases le_total (σ b₁) (σ b₂) with hle | hle
      · rw [max_eq_right hle, hσ b₂, hqb2]
      · rw [max_eq_left hle, hσ b₁, hqb1]
    apply z2_congr
    rw [hinter_iff_idx d hd hdpos Sd hSd_range p q hp.1 hq.1 a₁ a₂ b₁ b₂ ha hb hpa1 hpa2 hqb1 hqb2,
        hinter_iff_idx e he hepos Se hSe_range (f p) (f q) ((hdp_iff p).mpr hp.1) ((hdp_iff q).mpr hq.1)
          (min (σ a₁) (σ a₂)) (max (σ a₁) (σ a₂)) (min (σ b₁) (σ b₂)) (max (σ b₁) (σ b₂))
          hmin_lt_a hmin_lt_b hcur_ea1 hcur_ea2 hcur_eb1 hcur_eb2]
    exact idxInterlaces_zmod_aff c sgn a₁ a₂ b₁ b₂ ha hb hab1 hab2 hab3 hab4

private lemma mvInvariant_eq_of_step {d e : MVDiagram} (h : mvStep d e) :
    mvInvariant d = mvInvariant e := by
  rcases h with ⟨hd, he, hiso | hdet⟩
  · exact mvInvariant_eq_of_isotopy hd he hiso
  · exact mvInvariant_eq_of_detour hd he hdet

private lemma mvInvariant_eq_of_eqv {d e : MVDiagram} (h : Relation.EqvGen mvStep d e) :
    mvInvariant d = mvInvariant e := by
  induction h with
  | rel _ _ h => exact mvInvariant_eq_of_step h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro heqv
  have hinv := mvInvariant_eq_of_eqv heqv
  rw [mvInvariant_figure11_000, mvInvariant_figure11_012] at hinv
  exact absurd hinv (by decide)
