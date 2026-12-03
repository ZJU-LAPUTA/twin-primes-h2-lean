import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-! The Euler-product price of the small change of square-root cutoff tends uniformly to one with the dilation. -/
-- Credit: @ZJU-LAPUTA
open Filter Finset Real
open scoped Classical BigOperators Topology

-- The finite product ratio calculation is adapted from goldbach-lean, Apache-2.0.
private theorem euler_truncation_ratio (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    {w z K : ℝ} (hw : 2 ≤ w) (hwz : w < z)
    (hcut : ∀ p ∈ P, (p : ℝ) < z)
    (hdim : ∀ x y : ℝ, 2≤x → x<y → (∏ p ∈ P.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<y), (1-g p)⁻¹) ≤ log y/log x*(1+K/log x)) :
    (∏ p ∈ P.filter (fun p : ℕ => (p : ℝ) < w), (1 - g p)) /
        (∏ p ∈ P, (1 - g p)) ≤
      Real.log z / Real.log w * (1 + K / Real.log w) := by
  let B := P.filter (fun p : ℕ => (p : ℝ) < w)
  have hB : B ⊆ P := filter_subset _ _
  have hVB : (∏ p ∈ B, (1 - g p)) ≠ 0 :=
    ne_of_gt (prod_pos (fun p hp => sub_pos.mpr (hg p (hB hp)).2))
  have hpart : (∏ p ∈ P, (1 - g p)) =
      (∏ p ∈ B, (1 - g p)) * (∏ p ∈ P \ B, (1 - g p)) := by
    rw [mul_comm, ← prod_union sdiff_disjoint, sdiff_union_of_subset hB]
  have heq : P \ B =
      P.filter (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z) := by
    apply Finset.ext
    intro p
    constructor
    · intro hp
      obtain ⟨hpP,hpB⟩ := Finset.mem_sdiff.mp hp
      exact Finset.mem_filter.mpr ⟨hpP,hP p hpP,
        le_of_not_gt (fun h => hpB (Finset.mem_filter.mpr ⟨hpP,h⟩)),hcut p hpP⟩
    · intro hp
      obtain ⟨hpP,_,hw,_⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_sdiff.mpr ⟨hpP,fun h => (not_lt_of_ge hw) (Finset.mem_filter.mp h).2⟩
  change (∏ p ∈ B, (1 - g p)) / _ ≤ _
  rw [hpart, div_mul_eq_div_div, div_self hVB, one_div, ← prod_inv_distrib, heq]
  exact hdim w z hw hwz

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro K hK t ht
  refine ⟨t/4,by positivity,?_⟩
  intro e he het he8
  let c := 1+e+e^9
  have hc : 1<c := by dsimp [c]; linarith [pow_pos he 9]
  have hc0 : 0<c := zero_lt_one.trans hc
  have he1 : e≤1 := by linarith
  have h9 : e^9 ≤ e := by
    simpa using pow_le_pow_of_le_one he.le he1 (show 1≤9 by norm_num)
  have hpay : c ≤ 1+t/2 := by dsimp [c]; linarith
  have h0 : 0 < c⁻¹ := inv_pos.mpr hc0
  have hDlim : Tendsto (fun Q : ℝ => Q^c⁻¹) atTop atTop := tendsto_rpow_atTop h0
  have hlim : Tendsto (fun Q : ℝ => sqrt (Q^c⁻¹)) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp hDlim
  have hloglim := Real.tendsto_log_atTop.comp hlim
  let a := t/(2+t)
  have ha : 0<a := by dsimp [a]; positivity
  filter_upwards [eventually_gt_atTop (1:ℝ),hlim.eventually (eventually_ge_atTop (2:ℝ)),
    hloglim.eventually (eventually_ge_atTop (K/a))] with Q hQ hw2 hthreshold
  intro S hS hi
  let D := Q^c⁻¹
  let w := sqrt D
  let z := sqrt Q
  have hq0 : 0<Q := zero_lt_one.trans hQ
  have hD0 : 0≤D := Real.rpow_nonneg hq0.le _
  have hwz : w<z := by
    apply Real.sqrt_lt_sqrt hD0
    calc
      D < Q^(1:ℝ) := Real.rpow_lt_rpow_of_exponent_lt hQ (inv_lt_one_of_one_lt₀ hc)
      _ = Q := Real.rpow_one _
  have hwlog : 0<log w := Real.log_pos (by dsimp only [w,D] at *; linarith)
  have hlogQ : log Q≠0 := (Real.log_pos hQ).ne'
  have hratio : log z/log w=c := by
    dsimp only [z,w,D]
    rw [Real.log_sqrt hq0.le,Real.log_sqrt (Real.rpow_nonneg hq0.le _),Real.log_rpow hq0]
    field_simp [hc0.ne',hlogQ]
  have hKdiv : K/log w ≤ a := by
    apply (div_le_iff₀ hwlog).mpr
    have h := (div_le_iff₀ ha).mp hthreshold
    simpa only [mul_comm,w,D,Function.comp_def] using h
  let den (p : ℕ) := 1/((p:ℝ)-1)
  have hpden (p : ℕ) (hp : p∈S) : 0≤den p ∧ den p<1 := by
    have hodd : (2:ℝ)<p := by exact_mod_cast (hS p hp).2.1
    constructor
    · exact div_nonneg zero_le_one (by linarith)
    · exact (div_lt_one (by linarith : 0<(p:ℝ)-1)).mpr (by linarith)
  have hV : 0 < ∏ p ∈ S, (1-den p) := prod_pos (fun p hp => sub_pos.mpr (hpden p hp).2)
  have hb := euler_truncation_ratio S (fun p hp => (hS p hp).1) hpden (w:=w) (z:=z)
    hw2 hwz (fun p hp => (hS p hp).2.2) hi
  rw [hratio] at hb
  have hpay' : (1+t/2)*(1+a)=1+t := by
    dsimp [a]
    field_simp [show 2+t≠0 by linarith]
    <;> ring
  have hprice : c*(1+K/log w) ≤ 1+t := by
    rw [←hpay']
    exact mul_le_mul hpay (by linarith) (by positivity) (by positivity)
  simpa only [mul_comm (1+t)] using (div_le_iff₀ hV).mp (hb.trans hprice)

/-
Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright 2026 UyNewNas

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
