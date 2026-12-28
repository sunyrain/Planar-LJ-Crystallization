# 任意水平周期的长回折与接触恢复

[英文补稿](Strip-Recovery.pdf) · [LaTeX](Strip-Recovery.tex) · [数值证书核验](verify_strips.py) · [短周期交叉核对](check_strips.py) · [三角形回折](../README.md)

Jiangjie Qiu，2026 年 12 月 28 日，供数学审读的独立工作稿。OpenAI Codex 协助推导、程序和排版。

## 哪些结论已经有标号

[第 614 节定理 DA](https://github.com/sunyrain/Planar-LJ-Crystallization/blob/d2e8539d9bb4561dbb409ee07afc14dee1d9ffa5/research/2026-12-25/Triangular-Grids.tex) 处理标号给定的任意前向路径。每个应有的单位点对的实际长度都在 $[0.98,1.02]$，三角形定向为正，尾部满足原稿的可和条件。也可以用分离下界 $0.855$ 代替定向条件。**这个定理本身不恢复标号。**

## 新的无标号结论

沿用原稿第 157 节两种尾部条件之一。水平整数周期 $P\ge3$。平面提升中所有不同点对的距离均落在 $[0.98,1.02]\cup(1.22,\infty)$。把短区间内的全部点对作为接触。在深行截断，上方接触组成嵌入的三角剖分环带，上环简单。总差不超过 $10^{-5}$ 时，也可以从无孔和上环简单出发，按原稿第 629 节得到环带。

从晶体深层展开等边三角形，用 $0$ 表示水平向右，依次向深处转 $60^\circ$ 得到 $1$ 至 $5$。原稿 DB 处理上环只含 $0,1,5$ 的情况。[前一补稿](../Triangular-Ears.pdf) 放入任意多个 $540$ 和 $021$。本稿允许任意多个、任意长度的下列块和镜像，镜像指倒序后每个数字模 6 取负。

$$
W_k=54\,5^{k-2}0,\qquad C_k=54\,5^{k-1}1,\qquad k\ge2.
$$

这里指数表示重复次数。可以与单步 $0,1,5$ 任意循环拼接，仍须满足上述几何假设。第 14 节给出等价的读法。

1. 没有水平后退步 $3$。
2. 每段严格上升或严格下降至多一条后退斜边。任何水平步均分段。
3. 同一峰顶的两侧若各有后退斜边，两段之间至少有两条水平步。

特别地，只有一条后退步且它是斜边时，无需限制这段回折的高度。全稿没有上环长度减周期的上限。

令 $\delta=E_T-Pc(P)$，$\Delta=E_T-PH_\infty$，则 $\delta\ge\Delta$。只要有回折块，$\delta>0.0000116$。故 $\delta\le10^{-5}$ 时可以恢复完整半格，且 $\Delta\ge13\mathcal B$。这里 $\mathcal B$ 按原稿第 254 节使用恢复后的标号。

## 两种能量结论的区别

- 在原表面，指定的回折底点若有力的模大于 $0.11$，同时移动其整个平移轨道，能量改善超过 $0.000011613$。这一步直接比较 $\delta$。
- 其余情况可同时切去所有回折，每段留下前向斜坡。利用原表面的力与跨缝弦约束，$\Delta$ 严格大于回折块数乘 $0.04$。这一支的大余量不适用于上一个分支。
- 长度参数 $k\ge32$ 后，两端窗口分离。再多一步，估计下界增加 $0.088063$。第 13 节第 2 类的单块下界可为负，但另一侧必为第 5 类，两者只配一次，合计超过 $0.156059$。其余每块超过 $0.041611$。

## 复算与范围

Python 3.10 以上，使用标准库，保留断言。在本目录运行

```shell
python -I -B verify_strips.py
python -I -B check_strips.py
pdflatex -no-shell-escape -halt-on-error Strip-Recovery.tex
pdflatex -no-shell-escape -halt-on-error Strip-Recovery.tex
```

- [证书数据](strips.json.gz) 和 [核验日志](verify_strips.log) 包含 14,820 组对偶向量，共 398,121 个非零乘子。乘子只作候选，逐条用整数或有理数重算误差界。可另装 SciPy，以 `python -I -B verify_strips.py --build fresh.json.gz` 生成新文件。
- [周期核对日志](check_strips.log) 覆盖周期 3 至 6，循环移位去重后有 2,260 个形式块表、7,982 个待删顶点。程序重建相邻关系、整段收益和互逆配对，复用单对价格，在提升中保留所有相对平移，直接逐点求和检查递推上界。这些数不表示实际构型数。两套程序不替代几何和解析证明。
- 第 15 节的三个理想格实例分别违反第二、第三、第一条。它们没有近优性的主张。要得到无条件 $c(P)=H_\infty$，仍须控制短距规则失败、孔洞、重复顶点和其余简单回折，或者找到对这些情形同时生效的直接下界。

## English summary

The theorem removes the bound on return length under the three tests above. The proof uses simultaneous cuts, directional charges at the original sites, a projection constraint across a narrow opening and an exact recursion on a finite interval. The force split controls the gap above the infimum. The larger per-block estimate relative to the relaxed flat surface applies only in the small-force branch. Short-period checks are diagnostic. The unrestricted periodic equality is open.
