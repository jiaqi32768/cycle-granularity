module
public import CycleGranularity.ExpandCycle
public import CycleGranularity.Terminal
public import CycleGranularity.HMPRotation
public import CycleGranularity.CEGauge

@[expose] public section
open scoped BigOperators
namespace CycleGranular

/-- The terminal case: no weight two. -/
theorem terminal_granular {n : ℕ} (hn : 3≤n) (w : ℕ→ℕ)
    (hNoTwo : ∀ i<n, w i≠2) : granular (naturalCycle n w) := by
  classical
  by_cases hs : ∃ S, naturalCycle n w S
  · obtain ⟨S₀,h₀⟩ := hs
    have hw : ∀ i<n, w i=0 ∨ w i=1 ∨ w i=3 := by
      intro i hi
      have H := weight_bound n w h₀ hi
      have H2 := hNoTwo i hi
      omega
    let F := fixedEdges n w
    let ok := fun T => naturalCycle n (fun _=>1) T ∧ T⊆freeEdges n w
    have hg : granular ok := by
      have hmask := HMPUniform.Mask.granular_cycle (n-3) (freeEdges n w)
      have hn' : n-3+3=n := by omega
      rw [hn'] at hmask
      apply (granular_congr (ok:=fun T => cycleAllowed n (fun _=>1) T ∧ T⊆freeEdges n w) (ok':=ok) ?_).mp hmask
      intro T
      have eq := cycle_natural_equiv n hn (fun _=>1) T
      have H : ∀ i<n, extendWeight (fun _ : Fin n=>1) i=1 := by
        intro i hi; simp [extendWeight,hi]
      constructor
      · rintro ⟨A,B⟩
        obtain ⟨A1,A2⟩ := eq.mp A
        exact ⟨⟨A1,fun i hi=>by simpa [H i hi] using A2 i hi⟩,B⟩
      · rintro ⟨⟨A1,A2⟩,B⟩
        exact ⟨eq.mpr ⟨A1,fun i hi=>by simpa [H i hi] using A2 i hi⟩,B⟩
    have hf := (forced_granular_iff (F:=F) (ok:=ok)
      (fun T H => free_disjoint n w H.2)).mp hg
    exact (granular_congr (terminal_equiv hn w hw S₀ h₀)).mpr hf
  · exact granular_impossible (fun S H => hs ⟨S,H⟩)

theorem cycle_granular_aux (m : ℕ) :
    ∀ n (hn : 3≤n) (w : ℕ→ℕ), (twos n w).card=m → granular (naturalCycle n w) := by
  induction m using Nat.strong_induction_on with
  | ind m IH =>
    intro n hn w hm
    by_cases H : (twos n w).Nonempty
    · obtain ⟨i,hi⟩ := H
      have hi' : i<n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have h2 : w i=2 := (Finset.mem_filter.mp hi).2
      have Hcard : (twos (n+1) (splitWeight n w i)).card+1 = m := by
        rw [twos_split hi',Finset.card_map,← hm]
        exact Finset.card_erase_add_one hi
      have Hlt : (twos (n+1) (splitWeight n w i)).card < m := by omega
      have g := IH _ Hlt (n+1) (by omega) (splitWeight n w i) rfl
      exact (split_granular_iff hn hi' w h2).mpr g
    · apply terminal_granular hn w
      intro i hi h2
      exact H ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,h2⟩⟩

theorem cycle_granular_proof : cycleGranularStatement := by
  apply ce_concentration_of_edge_concentration
  intro n hn μ
  have h := cycle_granular_aux ((twos n (extendWeight μ)).card) n hn (extendWeight μ) rfl
  exact (granular_congr (cycle_natural_equiv n hn μ)).mpr h

end CycleGranular

