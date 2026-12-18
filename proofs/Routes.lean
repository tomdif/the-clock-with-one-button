import Local

/-! A shortest path in a thin space has no exits in its interior. -/
open Set Metric
noncomputable section
namespace Motion

variable {X : Type*} [MetricSpace X] {a b z : X} {f : ℝ → X}

lemma Leg.at_start (h : Leg a b f) : a ∈ track a b f :=
  ⟨0, left_mem_Icc.mpr dist_nonneg, h.start⟩

lemma Leg.at_finish (h : Leg a b f) : b ∈ track a b f :=
  ⟨dist a b, right_mem_Icc.mpr dist_nonneg, h.finish⟩

lemma Leg.read (h : Leg a b f) {x : X} (hx : x ∈ track a b f) :
    dist x a ∈ Icc 0 (dist a b) ∧ f (dist x a) = x := by
  obtain ⟨t, ht, rfl⟩ := hx
  rw [h.left ht]
  exact ⟨ht, rfl⟩

lemma Leg.split (h : Leg a b f) {x : X} (hx : x ∈ track a b f) :
    dist x a + dist x b = dist a b := by
  obtain ⟨t, ht, rfl⟩ := hx
  rw [h.left ht, h.right ht]
  ring

/-- Every interior point of any shortest arc has a neighborhood in that arc. -/
theorem open_inside (th : Thin X) (h : Leg a b f) :
    IsOpen (f '' Ioo 0 (dist a b)) := by
  obtain ⟨ε, he, thin⟩ := th
  apply Metric.isOpen_iff.mpr
  rintro _ ⟨s, ⟨hs, ht⟩, rfl⟩
  refine ⟨min ε (min s (dist a b - s)), lt_min he (lt_min hs (by linarith)), ?_⟩
  intro z hz
  rw [mem_ball, lt_min_iff, lt_min_iff] at hz
  let r := dist z (f s)
  have hr : 0 ≤ r := dist_nonneg
  have hl : s - r ∈ Ioo 0 (dist a b) := ⟨sub_pos.mpr hz.2.1, by linarith⟩
  have hu : s + r ∈ Ioo 0 (dist a b) :=
    ⟨by linarith, by have : r < dist a b - s := hz.2.2; linarith⟩
  have mid : s ∈ Icc 0 (dist a b) := ⟨hs.le, ht.le⟩
  have dl : dist (f (s-r)) (f s) = r := by
    rw [h.exactDist _ (Ioo_subset_Icc_self hl) _ mid, abs_of_nonpos (by linarith)]
    ring
  have du : dist (f (s+r)) (f s) = r := by
    rw [h.exactDist _ (Ioo_subset_Icc_self hu) _ mid, abs_of_nonneg (by linarith)]
    ring
  rcases thin _ z _ _ hz.1 dl du with e|e|e
  · exact ⟨_, hl, e.symm⟩
  · exact ⟨_, hu, e.symm⟩
  · have d := h.exactDist _ (Ioo_subset_Icc_self hl) _ (Ioo_subset_Icc_self hu)
    rw [e, dist_self, eq_comm, abs_eq_zero] at d
    have : z = f s := dist_eq_zero.mp (show r = 0 by linarith)
    exact ⟨s, ⟨hs,ht⟩, this.symm⟩

/-- From outside a shortest arc, any trip into its interior must use one end. -/
theorem via_end (tr : Travel X) (th : Thin X) (h : Leg a b f)
    (hz : z ∉ track a b f) {s : ℝ} (hs : s ∈ Ioo 0 (dist a b)) :
    dist z (f s) = min (dist z a + s) (dist z b + (dist a b - s)) := by
  obtain ⟨g, hg⟩ := tr z (f s)
  have through : a ∈ track z (f s) g ∨ b ∈ track z (f s) g := by
    by_contra! no
    have cover : track z (f s) g ⊆ f '' Ioo 0 (dist a b) ∪ (track a b f)ᶜ := by
      intro w hw
      by_cases mem : w ∈ track a b f
      · obtain ⟨t, ⟨h0,hd⟩, rfl⟩ := mem
        left
        refine ⟨t, ⟨lt_of_le_of_ne h0 ?_, lt_of_le_of_ne hd ?_⟩, rfl⟩
        · intro e
          rw [← e, h.start] at hw
          exact no.1 hw
        · intro e
          rw [e, h.finish] at hw
          exact no.2 hw
      exact Or.inr mem
    have incl : f '' Ioo 0 (dist a b) ⊆ track a b f :=
      image_mono Ioo_subset_Icc_self
    have pr : IsPreconnected (track z (f s) g) := isPreconnected_Icc.image g hg.cont
    rcases pr.subset_or_subset (open_inside th h) h.closed.isOpen_compl
        (disjoint_compl_right.mono_left incl) cover with l|r
    · exact hz (incl (l hg.at_start))
    · exact r hg.at_finish (incl ⟨s,hs,rfl⟩)
  have ha := dist_triangle z a (f s)
  have hb := dist_triangle z b (f s)
  rw [dist_comm a, h.left (Ioo_subset_Icc_self hs)] at ha
  rw [dist_comm b, h.right (Ioo_subset_Icc_self hs)] at hb
  apply le_antisymm (le_min ha hb)
  rcases through with l|r
  · have eq := hg.split l
    rw [dist_comm a z, dist_comm a, h.left (Ioo_subset_Icc_self hs)] at eq
    exact min_le_of_left_le eq.le
  · have eq := hg.split r
    rw [dist_comm b z, dist_comm b, h.right (Ioo_subset_Icc_self hs)] at eq
    exact min_le_of_right_le eq.le

/-- Every point lies on a shortest trip between the endpoints of a diameter. -/
theorem antipodal (tr : Travel X) (th : Thin X) (bound : ∀ u v : X, dist u v ≤ dist a b)
    (h : Leg a b f) (x : X) : dist x a + dist x b = dist a b := by
  by_cases mem : x ∈ track a b f
  · exact h.split mem
  have ha : 0 < dist x a := dist_pos.mpr fun e => mem (e ▸ h.at_start)
  have hb : 0 < dist x b := dist_pos.mpr fun e => mem (e ▸ h.at_finish)
  have A := bound x a
  have B := bound x b
  let t := (dist x b + dist a b - dist x a) / 2
  have ht : t ∈ Ioo 0 (dist a b) := by unfold t; constructor <;> linarith
  have lim := bound x (f t)
  rw [via_end tr th h mem ht, min_le_iff] at lim
  have low := dist_triangle a x b
  rw [dist_comm a x] at low
  unfold t at lim
  rcases lim with lim|lim <;> linarith
lemma outside_near (tr : Travel X) (th : Thin X) (h : Leg a b f)
    (hz : z ∉ track a b f) {g : ℝ → X} (hg : Leg a z g)
    {t : ℝ} (ht : t ∈ Ioo 0 (dist a b)) (ht' : t ≤ dist a z) (le : dist a z ≤ dist a b) : g t ≠ f t := by
  intro e
  have d := hg.right ⟨ht.1.le, ht'⟩
  rw [e, dist_comm, via_end tr th h hz ht, dist_comm a z, min_def] at d
  have pos := ht.1
  have posb : 0 < dist z b := dist_pos.mpr fun eq => hz (eq ▸ h.at_finish)
  rw [dist_comm a z] at le
  split at d <;> linarith

/-- Points off a fixed arc are nested along any shortest path from its start
to the more distant point, as long as that path is no longer than the arc. -/
theorem other_side (tr : Travel X) (th : Thin X) (h : Leg a b f)
    {x y : X} (hx : x ∉ track a b f) (hy : y ∉ track a b f)
    (hxy : dist a x ≤ dist a y) (hyb : dist a y ≤ dist a b) :
    dist x y = dist a y - dist a x := by
  obtain ⟨g, hg⟩ := tr a x
  obtain ⟨k, hk⟩ := tr a y
  have pos : 0 < dist a x := dist_pos.mpr fun e => hx (e ▸ h.at_start)
  obtain ⟨ε, he, thin⟩ := id th
  obtain ⟨t, ht, he'⟩ := exists_between (lt_min he pos)
  obtain ⟨hte, htx⟩ := lt_min_iff.mp he'
  have hty := htx.trans_le hxy
  have htD : t ∈ Ioo 0 (dist a b) := ⟨ht, hty.trans_le hyb⟩
  have dx := hg.left ⟨ht.le, htx.le⟩
  have dy := hk.left ⟨ht.le, hty.le⟩
  have df := h.left (Ioo_subset_Icc_self htD)
  have same : g t = k t := by
    rcases thin a (g t) (k t) (f t) (dx.trans_lt hte) (dy.trans dx.symm)
        (df.trans dx.symm) with e | e | e
    · exact e
    · exact (outside_near tr th h hx hg htD htx.le (hxy.trans hyb) e).elim
    · exact (outside_near tr th h hy hk htD hty.le hyb e).elim
  by_cases mem : x ∈ track a y k
  · have d := hk.split mem
    rw [dist_comm x a] at d
    linarith
  have eq := hg.right ⟨ht.le, htx.le⟩
  rw [same, dist_comm, via_end tr th hk mem (show t ∈ Ioo 0 (dist a y) from ⟨ht,hty⟩),
      dist_comm x a, min_def] at eq
  have nn := dist_nonneg (x := x) (y := y)
  split at eq <;> linarith

/-- The reverse direction near one endpoint exists by moving the midpoint. -/
lemma short_reverse (mob : Mobile X) (h : Leg a b f) {r : ℝ} (hr : 0 < r)
    (small : r < dist a b / 2) : ∃ y, y ∉ track a b f ∧ dist y a = r := by
  let m := dist a b / 2
  have ht : m ∈ Icc 0 (dist a b) := by unfold m; constructor <;> linarith
  have hl : m - r ∈ Icc 0 (dist a b) := by unfold m; constructor <;> linarith
  have hu : m + r ∈ Icc 0 (dist a b) := by unfold m; constructor <;> linarith
  obtain ⟨g, hg⟩ := mob (f m) a
  have dl : dist (g (f (m-r))) a = r := by
    rw [← hg, g.dist_eq, h.exactDist _ hl _ ht, abs_of_nonpos (by linarith)]
    ring
  have du : dist (g (f (m+r))) a = r := by
    rw [← hg, g.dist_eq, h.exactDist _ hu _ ht, abs_of_nonneg (by linarith)]
    ring
  by_cases mem : g (f (m-r)) ∈ track a b f
  · refine ⟨_, ?_, du⟩
    intro mem'
    have eq := (h.read mem).2
    have eq' := (h.read mem').2
    rw [dl] at eq
    rw [du] at eq'
    have p := g.injective (eq.symm.trans eq')
    have u := h.exactDist _ hl _ hu
    rw [p, dist_self, eq_comm, abs_eq_zero] at u
    linarith
  exact ⟨_, mem, dl⟩

/-- Every intermediate distance occurs on the reverse side. -/
theorem other_exists (tr : Travel X) (mob : Mobile X) (th : Thin X)
    (bound : ∀ u v : X, dist u v ≤ dist a b) (h : Leg a b f)
    {s : ℝ} (hs : s ∈ Ioo 0 (dist a b)) : ∃ z, z ∉ track a b f ∧ dist z a = s := by
  obtain ⟨s0,sd⟩ := hs
  obtain ⟨r,hr,hi⟩ := exists_between (lt_min s0 (show 0 < dist a b / 2 by linarith))
  obtain ⟨rs,rD⟩ := lt_min_iff.mp hi
  obtain ⟨y,hy,dy⟩ := short_reverse mob h hr rD
  have ay := antipodal tr th bound h y
  obtain ⟨g,hg⟩ := tr y b
  have ht : s-r ∈ Icc 0 (dist y b) := by constructor <;> linarith
  have az := antipodal tr th bound h (g (s-r))
  rw [hg.right ht] at az
  have dz : dist (g (s-r)) a = s := by linarith
  refine ⟨_, ?_, dz⟩
  intro mem
  have e := (h.read mem).2
  rw [dz] at e
  have d := hg.left ht
  rw [← e, dist_comm, via_end tr th h hy (show s ∈ Ioo 0 (dist a b) from ⟨s0,sd⟩),
      min_def] at d
  split at d <;> linarith

#print axioms open_inside
#print axioms via_end
#print axioms antipodal
#print axioms other_side
#print axioms other_exists
end Motion
