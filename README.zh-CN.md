# Frobenius7 · 七元域上的四次曲面与扭三次曲线

[English](README.md) · [主定理](BN/Main.lean) · [单文件证明](Standalone/Frobenius7.lean)

这里给出 [Berardini 和 Nardi 猜想 1](https://arxiv.org/pdf/2111.09578v2#page=12) 的一个候选反例。取

$$
F=WX^3-ZY^3+(W^2-Z^2)(WZ-2XY),\qquad
H=\sum_{U\in\{W,X,Y,Z\}}U^7\partial_U F.
$$

在七元域上，考虑四次曲面 $S=V(F)$ 和标准扭三次曲线 $T([s:t])=[s^3:s^2t:st^2:t^3]$。
猜想要求 $V(F,H)$ 中非平面且 Frobenius 经典的曲线分支次数严格大于 $7$。这里的候选分支 $T$ 次数为 $3$。

## 如何复现

安装 Git、[elan](https://github.com/leanprover/elan) 和 Python 3.9 或更高版本。首次运行需要联网。

```sh
git clone https://github.com/mdyy-code/frobenius7-lean.git
cd frobenius7-lean
python verify.py --fetch
```

复查时可直接运行 `python verify.py`。脚本只依赖 Python 标准库，会比对两版的证明正文和外部导入，构建全部模块，分别检查两版的八项公理报告。也可直接使用 [README 中的 Lake 命令](README.md#reproduce-the-check)。两版定义了同名对象，请分别检查。

## 如何审阅

1. 打开 [BN/Main.lean](BN/Main.lean)，先读 `QuarticCase` 的全部假设。`BN.example_over_F7` 在 `ZMod 7` 上给出方程，并在其代数闭包上验证几何条件。
2. 检查 [BN/Component.lean](BN/Component.lean) 中的 `open_eq` 和 `component`。代入参数只能得到包含关系。这里还在与曲线相交的开集上消元，再用不可约性证明极大性。
3. 检查 [BN/Degree.lean](BN/Degree.lean)。次数按超平面截面的根及其重数计算，包括无穷远点。Frobenius 行列式为 $(t^7-t)^3$，它在七元域的所有元素上都为零，但在代数闭包上不恒为零。
4. 返回主文件。`BN.counterexample` 证明 `¬ BN.DegreePrediction7`，即原次数下界在七元域光滑四次曲面与标准扭三次曲线这一坐标特例中不成立。

Lean 采用仿射锥上的多项式消失判据、射影雅可比判据和显式截面计数。坐标判据与论文中射影几何概念的对应、光滑推出正规等一般性结论仍须由读者核对。主定理只依赖 `propext`、`Classical.choice`、`Quot.sound`。

本项目尚未经同行评审，优先权与新颖性尚待核实。选题、反例构造、数学论证、Lean 证明和文档编写均有 OpenAI ChatGPT/Codex 深度参与。欢迎指出数学论证或形式化表述中的问题。
